import OMAStatements.S_oeis_a319894

/-!
Proof of OEIS A319894 (Zhi-Wei Sun conjecture on inversions of fourth powers under the absolute
least residue modulo an odd prime p).

Case p ≡ 3 (mod 4): i ↦ R(i^2, p) is a permutation τ of {1, ..., (p-1)/2}, and i ↦ R(i^4, p) is
τ ∘ τ, whose inversion count has even parity.

Case p ≡ 5 (mod 8): φ(i) = R(a*i, p) (with a^2 ≡ -1 mod p) is a fixed-point-free involution on
{1, ..., 2m} splitting it into m = (p-1)/4 orbits. Every two distinct orbits have distinct
R(i^4, p) values, so r(p) ≡ crossings(φ) (mod 2). Using the floor-sum identity
inv(R(c*-, n)) = |S_+| * |S_-| for odd n and gcd(c, n) = 1, we get inv(φ) = m^2, hence
crossings(φ) ≡ m(m-1)/2 ≡ (p-5)/8 (mod 2).

Case p ≡ 1 (mod 8): ψ(i) = R(b*i, p) (with b^4 ≡ -1 mod p) groups the 2m = 4k φ-orbits into
k = (p-1)/8 quads. r(p) ≡ crossings(φ) + same_quad_cross ≡ k + same_quad_cross (mod 2).
Evaluating the Galois-invariant product ∏_Q 16 * Δ_Q^{cos} in ℂ gives (-1)^same_quad_cross * p =
legendreSym p (a - 1) * p = legendreSym p (a + 1) * p, and (a + 1)^2 ≡ 2 * b^2 (mod p) ties
(-1)^(k + same_quad_cross) to the quadratic character of √2 mod p, i.e. 2 being a quartic residue.
-/

namespace A319894Proof

open Finset OMA.S_oeis_a319894

/-! ## Basic properties of `R` and `r` -/

lemma R_le_half {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) : R k p ≤ (p - 1) / 2 := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_pos {k p : ℕ} (hk : ¬ p ∣ k) (hp0 : 0 < p) : 1 ≤ R k p := by
  unfold R
  have hm0 : k % p ≠ 0 := fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hlt : k % p < p := Nat.mod_lt k hp0
  omega

lemma R_mem_Icc {k p : ℕ} (hp : p % 2 = 1) (hp0 : 0 < p) (hk : ¬ p ∣ k) :
    R k p ∈ Icc 1 ((p - 1) / 2) :=
  mem_Icc.mpr ⟨R_pos hk hp0, R_le_half hp hp0⟩

lemma R_eq_self {x p : ℕ} (hx : x ≤ (p - 1) / 2) (hp : p % 2 = 1) : R x p = x := by
  unfold R
  have hxp : x < p := by omega
  rw [Nat.mod_eq_of_lt hxp]
  omega

lemma R_zmod_eq {k p : ℕ} (hp0 : 0 < p) :
    (R k p : ZMod p) = (k : ZMod p) ∨ (R k p : ZMod p) = -(k : ZMod p) := by
  unfold R
  have hlt : k % p < p := Nat.mod_lt k hp0
  by_cases h : k % p ≤ p - k % p
  · rw [min_eq_left h]
    left
    simp [ZMod.natCast_mod]
  · rw [min_eq_right (le_of_not_ge h)]
    right
    have hsub : ((p - k % p : ℕ) : ZMod p) = (p : ZMod p) - (k % p : ZMod p) :=
      Nat.cast_sub (le_of_lt hlt)
    rw [hsub, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

lemma R_eq_iff_zmod {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R a p = R b p ↔ (a : ZMod p) = (b : ZMod p) ∨ (a : ZMod p) = -(b : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  constructor
  · intro hab
    rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
    rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
    rw [hab] at ha
    · left; exact ha.symm.trans hb
    · right; exact ha.symm.trans hb
    · right
      exact neg_eq_iff_eq_neg.mp (ha.symm.trans hb)
    · left
      have h1 : -(a : ZMod p) = -(b : ZMod p) := ha.symm.trans hb
      exact neg_inj.mp h1
  · intro hab
    have hle_a := R_le_half (k := a) hp hp0
    have hle_b := R_le_half (k := b) hp hp0
    have hz : (R a p : ZMod p) = (R b p : ZMod p) ∨ (R a p : ZMod p) = -(R b p : ZMod p) := by
      rcases R_zmod_eq (k := a) hp0 with ha | ha <;>
      rcases R_zmod_eq (k := b) hp0 with hb | hb <;>
      rw [ha, hb]
      · exact hab
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [right; left] <;> simp [h]
      · rcases hab with h | h <;> [left; right] <;> simp [h]
    rcases hz with h | h
    · have hval := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    · have h0 : ((R a p + R b p : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [h, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hsum : R a p + R b p < p := by omega
      have : R a p + R b p = 0 := Nat.eq_zero_of_dvd_of_lt h0 hsum
      omega

lemma R_pow_sq {k p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (R k p ^ 2) p = R (k ^ 2) p := by
  rw [R_eq_iff_zmod hp0 hp]
  rcases R_zmod_eq (k := k) hp0 with h | h
  · left; push_cast; rw [h]
  · left; push_cast; rw [h, neg_sq]

lemma R_pow_four_of_R_eq {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) (h : R a p = R b p) :
    R (a ^ 4) p = R (b ^ 4) p := by
  rw [R_eq_iff_zmod hp0 hp] at h ⊢
  rcases h with h | h
  · left; push_cast; rw [h]
  · left; push_cast; rw [h]; ring

lemma R_mul_R_left {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (R a p * b) p = R (a * b) p := by
  rw [R_eq_iff_zmod hp0 hp]
  rcases R_zmod_eq (k := a) hp0 with h | h
  · left; push_cast; rw [h]
  · right; push_cast; rw [h, neg_mul]

lemma R_mul_R_right {a b p : ℕ} (hp0 : 0 < p) (hp : p % 2 = 1) :
    R (a * R b p) p = R (a * b) p := by
  rw [mul_comm a (R b p), mul_comm a b]
  exact R_mul_R_left hp0 hp

lemma Icc_zmod_eq_or_neg_eq {x y p : ℕ} (_hx1 : 1 ≤ x) (hx2 : x ≤ (p - 1) / 2)
    (_hy1 : 1 ≤ y) (hy2 : y ≤ (p - 1) / 2) (hp : p % 2 = 1)
    (hz : (x : ZMod p) = (y : ZMod p) ∨ (x : ZMod p) = -(y : ZMod p)) : x = y := by
  have hp0 : 0 < p := by omega
  have hrx : R x p = x := R_eq_self hx2 hp
  have hry : R y p = y := R_eq_self hy2 hp
  rw [← hrx, ← hry]
  exact (R_eq_iff_zmod hp0 hp).mpr hz

/-! ## Inversion count and permutation parity -/

def orderedPairs (h : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2)

lemma mem_orderedPairs {h : ℕ} {ij : ℕ × ℕ} :
    ij ∈ orderedPairs h ↔ ij.1 ∈ Icc 1 h ∧ ij.2 ∈ Icc 1 h ∧ ij.1 < ij.2 := by
  simp only [orderedPairs, Finset.mem_filter, Finset.mem_product]
  tauto

def invCount (h : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2 ∧ f ij.2 < f ij.1)).card

lemma r_eq_invCount (p : ℕ) : r p = invCount ((p - 1) / 2) (fun i => R (i ^ 4) p) := rfl

lemma invCount_eq_filter_orderedPairs (h : ℕ) (f : ℕ → ℕ) :
    invCount h f = ((orderedPairs h).filter (fun ij => f ij.2 < f ij.1)).card := by
  unfold invCount orderedPairs
  congr 1
  ext ij
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

private lemma prod_diff_comp (h : ℕ) (φ : ℕ → ℚ) (f : ℕ → ℕ)
    (hf_mem : ∀ i ∈ Icc 1 h, f i ∈ Icc 1 h)
    (hf_inj : Set.InjOn f (Icc 1 h)) :
    (∏ ij ∈ orderedPairs h, (φ (f ij.2) - φ (f ij.1))) =
      ((-1 : ℚ) ^ invCount h f) *
        ∏ ij ∈ orderedPairs h, (φ ij.2 - φ ij.1) := by
  let g : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if f ij.1 < f ij.2 then (f ij.1, f ij.2) else (f ij.2, f ij.1)
  have hsurj : ∀ x ∈ Icc 1 h, ∃ y ∈ Icc 1 h, f y = x := by
    have hcard : (Icc 1 h).image f = Icc 1 h := by
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_image.mp hz with ⟨y, hy, rfl⟩
        exact hf_mem y hy
      · rw [card_image_of_injOn hf_inj]
    intro x hx
    rw [← hcard] at hx
    exact mem_image.mp hx
  have hprod_eq :
      ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) =
        ∏ ij ∈ orderedPairs h, (φ ij.2 - φ ij.1) := by
    refine Finset.prod_bij (fun ij _ => g ij) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hne : f ij.1 ≠ f ij.2 := fun heq => Nat.ne_of_lt hij.2.2 (hf_inj hij.1 hij.2.1 heq)
      dsimp only [g]
      split_ifs with hlt
      · exact ⟨hf_mem _ hij.1, hf_mem _ hij.2.1, hlt⟩
      · exact ⟨hf_mem _ hij.2.1, hf_mem _ hij.1, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      dsimp only [g] at heq
      split_ifs at heq with h1 h2
      · exact Prod.ext (hf_inj hab.1 hcd.1 (congrArg Prod.fst heq))
          (hf_inj hab.2.1 hcd.2.1 (congrArg Prod.snd heq))
      · have h12 := hf_inj hab.1 hcd.2.1 (congrArg Prod.fst heq)
        have h21 := hf_inj hab.2.1 hcd.1 (congrArg Prod.snd heq)
        omega
      · have h21 := hf_inj hab.2.1 hcd.1 (congrArg Prod.fst heq)
        have h12 := hf_inj hab.1 hcd.2.1 (congrArg Prod.snd heq)
        omega
      · exact Prod.ext (hf_inj hab.1 hcd.1 (congrArg Prod.snd heq))
          (hf_inj hab.2.1 hcd.2.1 (congrArg Prod.fst heq))
    · intro uv huv
      rw [mem_orderedPairs] at huv
      obtain ⟨i, hi, hfi⟩ := hsurj uv.1 huv.1
      obtain ⟨j, hj, hfj⟩ := hsurj uv.2 huv.2.1
      have hij_ne : i ≠ j := by rintro rfl; rw [hfi] at hfj; exact Nat.ne_of_lt huv.2.2 hfj
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · refine ⟨(i, j), mem_orderedPairs.mpr ⟨hi, hj, hij⟩, ?_⟩
        dsimp only [g]
        rw [if_pos (by rw [hfi, hfj]; exact huv.2.2), hfi, hfj]
      · refine ⟨(j, i), mem_orderedPairs.mpr ⟨hj, hi, hij⟩, ?_⟩
        dsimp only [g]
        rw [if_neg (by rw [hfi, hfj]; exact not_lt_of_gt huv.2.2), hfi, hfj]
  rw [← hprod_eq]
  have hsplit : ∀ ij ∈ orderedPairs h,
      (φ (f ij.2) - φ (f ij.1)) =
        (if f ij.2 < f ij.1 then (-1 : ℚ) else 1) * (φ (g ij).2 - φ (g ij).1) := by
    intro ij hij
    rw [mem_orderedPairs] at hij
    have hne : f ij.1 ≠ f ij.2 := fun heq => Nat.ne_of_lt hij.2.2 (hf_inj hij.1 hij.2.1 heq)
    dsimp only [g]
    by_cases hlt : f ij.1 < f ij.2
    · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]; ring
    · rw [if_pos (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm), if_neg hlt]; ring
  calc ∏ ij ∈ orderedPairs h, (φ (f ij.2) - φ (f ij.1))
      = (∏ ij ∈ orderedPairs h, if f ij.2 < f ij.1 then (-1 : ℚ) else 1) *
          ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl hsplit
    _ = (-1 : ℚ) ^ invCount h f * ∏ ij ∈ orderedPairs h, (φ (g ij).2 - φ (g ij).1) := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            invCount_eq_filter_orderedPairs]

lemma invCount_comp_sq_even (h : ℕ) (f : ℕ → ℕ)
    (hf_mem : ∀ i ∈ Icc 1 h, f i ∈ Icc 1 h)
    (hf_inj : Set.InjOn f (Icc 1 h)) :
    invCount h (fun i => f (f i)) % 2 = 0 := by
  let P : ℚ := ∏ ij ∈ orderedPairs h, ((ij.2 : ℚ) - ij.1)
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ij hij
    rw [mem_orderedPairs] at hij
    have : (ij.1 : ℚ) < ij.2 := Nat.cast_lt.mpr hij.2.2
    linarith
  have hcomp_mem : ∀ i ∈ Icc 1 h, f (f i) ∈ Icc 1 h := fun i hi => hf_mem _ (hf_mem i hi)
  have hcomp_inj : Set.InjOn (fun i => f (f i)) (Icc 1 h) := by
    intro i hi j hj hij
    exact hf_inj hi hj (hf_inj (hf_mem i hi) (hf_mem j hj) hij)
  have h1 := prod_diff_comp h (fun x => (x : ℚ)) f hf_mem hf_inj
  have h2 := prod_diff_comp h (fun x => (x : ℚ)) (fun i => f (f i)) hcomp_mem hcomp_inj
  have h3 := prod_diff_comp h (fun x => (f x : ℚ)) f hf_mem hf_inj
  rw [h1] at h3
  rw [h3] at h2
  have hpow : (-1 : ℚ) ^ invCount h (fun i => f (f i)) =
      (-1 : ℚ) ^ invCount h f * (-1 : ℚ) ^ invCount h f := by
    apply mul_right_cancel₀ hP_ne
    linear_combination -h2
  have hsq : ((-1 : ℚ) ^ invCount h f) * ((-1 : ℚ) ^ invCount h f) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hsq] at hpow
  rcases Nat.mod_two_eq_zero_or_one (invCount h (fun i => f (f i))) with heven | hodd
  · exact heven
  · exfalso
    have heq : invCount h (fun i => f (f i)) = 2 * (invCount h (fun i => f (f i)) / 2) + 1 := by
      omega
    rw [heq, pow_add, pow_mul] at hpow
    norm_num at hpow

/-! ## Case p ≡ 3 (mod 4) -/

theorem case_mod4_eq_3 {p : ℕ} (hp_prime : p.Prime) (hp3 : p % 4 = 3) : r p % 2 = 0 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  let h := (p - 1) / 2
  let τ : ℕ → ℕ := fun i => R (i ^ 2) p
  have h_tau_mem : ∀ i ∈ Icc 1 h, τ i ∈ Icc 1 h := by
    intro i hi
    apply R_mem_Icc hp_odd hp0
    intro hdvd
    have h1 : (i : ZMod p) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hdvd
    have h2 : (i : ZMod p) = 0 := sq_eq_zero_iff.mp h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hi_pos : 1 ≤ i := (mem_Icc.mp hi).1
    have hi_le : i < p := by have := (mem_Icc.mp hi).2; omega
    exact absurd (Nat.eq_zero_of_dvd_of_lt h2 hi_le) (by omega)
  have h_no_neg_one : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have h_tau_inj : Set.InjOn τ (Icc 1 h) := by
    intro i hi j hj hij
    dsimp only [τ] at hij
    rw [R_eq_iff_zmod hp0 hp_odd] at hij
    rcases hij with heq | hneg
    · have hsq : ((i : ZMod p) - j) * ((i : ZMod p) + j) = 0 := by
        push_cast at heq
        linear_combination heq
      rcases mul_eq_zero.mp hsq with hsub | hadd
      · have hsub' : (i : ZMod p) = j := sub_eq_zero.mp hsub
        exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
          (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hp_odd (Or.inl hsub')
      · have hadd' : (i : ZMod p) = -j := eq_neg_of_add_eq_zero_left hadd
        exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
          (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hp_odd (Or.inr hadd')
    · exfalso
      have hj0 : (j : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hj).1
        have := (mem_Icc.mp hj).2
        have := Nat.eq_zero_of_dvd_of_lt h0 (by omega)
        omega
      apply h_no_neg_one
      refine ⟨(i : ZMod p) / (j : ZMod p), ?_⟩
      push_cast at hneg
      field_simp
      linear_combination -hneg
  have h_eq : (fun i => R (i ^ 4) p) = (fun i => τ (τ i)) := by
    ext i
    dsimp only [τ]
    rw [R_pow_sq hp0 hp_odd]
    ring_nf
  rw [r_eq_invCount, h_eq]
  exact invCount_comp_sq_even h τ h_tau_mem h_tau_inj

/-! ## Exact inversion count of `i ↦ R (c * i) n` -/

lemma R_mul_lt_iff_floor_parity {n h c i j : ℕ} (hn : n = 2 * h + 1)
    (hc : Nat.Coprime c n) (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ h) :
    R (c * j) n < R (c * i) n ↔ ((c * (j + i)) / n + (c * (j - i)) / n) % 2 = 1 := by
  have hn0 : 0 < n := by omega
  have hc0 : 0 < c := by
    by_contra h0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, Nat.coprime_zero_left] at hc
    omega
  have hdvd : ∀ k, 1 ≤ k → k ≤ n - 1 → ¬ n ∣ c * k := by
    intro k hk1 hk2 hd
    have hnk : n ∣ k := hc.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hnk (by omega)) (by omega)
  have hnd_i := hdvd i (by omega) (by omega)
  have hnd_j := hdvd j (by omega) (by omega)
  have hnd_sub := hdvd (j - i) (by omega) (by omega)
  have hnd_add := hdvd (j + i) (by omega) (by omega)
  set qi := (c * i) / n
  set a := (c * i) % n
  set qj := (c * j) / n
  set b := (c * j) % n
  have hi_eq : c * i = qi * n + a := by rw [mul_comm qi n, Nat.div_add_mod]
  have hj_eq : c * j = qj * n + b := by rw [mul_comm qj n, Nat.div_add_mod]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hnd_i (Nat.dvd_of_mod_eq_zero h0))
  have ha2 : a ≤ n - 1 := by have := Nat.mod_lt (c * i) hn0; omega
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hnd_j (Nat.dvd_of_mod_eq_zero h0))
  have hb2 : b ≤ n - 1 := by have := Nat.mod_lt (c * j) hn0; omega
  have hlt_mul : c * i < c * j := Nat.mul_lt_mul_of_pos_left hij hc0
  have hab_ne : a ≠ b := by
    intro heq
    apply hnd_sub
    have hdiff : c * (j - i) = (qj - qi) * n := by
      have hqi_le : qi ≤ qj := by nlinarith
      zify [Nat.le_of_lt hij, hqi_le]
      linarith
    exact ⟨qj - qi, by rw [hdiff, mul_comm]⟩
  have hab_sum_ne : a + b ≠ n := by
    intro heq
    apply hnd_add
    have hsum : c * (j + i) = (qj + qi + 1) * n := by
      rw [mul_add, hj_eq, hi_eq]
      linarith
    exact ⟨qj + qi + 1, by rw [hsum, mul_comm]⟩
  have hq_add : (c * (j + i)) / n = qj + qi + (if n < a + b then 1 else 0) := by
    have hmul_sum : (qj + qi) * n = qj * n + qi * n := add_mul qj qi n
    split_ifs with hgt
    · have hsum : c * (j + i) = (a + b - n) + (qj + qi + 1) * n := by
        have h1 : (qj + qi + 1) * n = qj * n + qi * n + n := by ring
        rw [mul_add, hj_eq, hi_eq, h1]
        omega
      rw [hsum, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
      omega
    · have hsum : c * (j + i) = (a + b) + (qj + qi) * n := by
        rw [mul_add, hj_eq, hi_eq, hmul_sum]; ring
      rw [hsum, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
      omega
  have hqi_le : qi ≤ qj := Nat.div_le_div_right (le_of_lt hlt_mul)
  have hq_sub : (c * (j - i)) / n = qj - qi - (if b < a then 1 else 0) := by
    split_ifs with hlt
    · have hqi_lt : qi < qj := by
        by_contra hge
        have heq : qi = qj := by omega
        rw [heq] at hi_eq
        omega
      have hdiff : c * (j - i) = (n + b - a) + (qj - qi - 1) * n := by
        have h1 : (qj - qi) * n = (qj - qi - 1) * n + n := by
          have hsub : qj - qi = (qj - qi - 1) + 1 := by omega
          conv_lhs => rw [hsub, add_mul, one_mul]
        have h2 : qj * n - qi * n = (qj - qi) * n := (Nat.sub_mul qj qi n).symm
        have hcj_ge : c * i ≤ c * j := le_of_lt hlt_mul
        rw [Nat.mul_sub_left_distrib, hj_eq, hi_eq]
        omega
      rw [hdiff, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add]
    · have hba : a ≤ b := by omega
      have hdiff : c * (j - i) = (b - a) + (qj - qi) * n := by
        zify [Nat.le_of_lt hij, hqi_le, hba]
        have h1 : (c : ℤ) * i = (qi : ℤ) * n + a := by exact_mod_cast hi_eq
        have h2 : (c : ℤ) * j = (qj : ℤ) * n + b := by exact_mod_cast hj_eq
        linear_combination h2 - h1
      rw [hdiff, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add, Nat.sub_zero]
  have hqi_lt_if : b < a → qi < qj := by
    intro hlt
    by_contra hge
    have heq : qi = qj := by omega
    rw [heq] at hi_eq
    omega
  rw [hq_add, hq_sub]
  unfold R
  change min b (n - b) < min a (n - a) ↔ _
  by_cases hgt : n < a + b <;> by_cases hlt : b < a
  · have hq1 : qi < qj := hqi_lt_if hlt
    simp only [hgt, hlt, ↓reduceIte]
    omega
  · simp only [hgt, hlt, ↓reduceIte]
    omega
  · have hq1 : qi < qj := hqi_lt_if hlt
    simp only [hgt, hlt, ↓reduceIte]
    omega
  · simp only [hgt, hlt, ↓reduceIte]
    omega

lemma inv_R_eq_mul (n h c : ℕ) (hn : n = 2 * h + 1) (hpos : 0 < h) (hc : Nat.Coprime c n) :
    invCount h (fun i => R (c * i) n) =
      ((Icc 1 h).filter (fun i => (c * i) % n ≤ h)).card *
      ((Icc 1 h).filter (fun i => h < (c * i) % n)).card := by
  have hn0 : 0 < n := by omega
  have h_odd : n % 2 = 1 := by omega
  have hc0 : 0 < c := by
    by_contra h0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, Nat.coprime_zero_left] at hc
    omega
  have hdvd : ∀ k, 1 ≤ k → k ≤ n - 1 → ¬ n ∣ c * k := by
    intro k hk1 hk2 hd
    have hnk : n ∣ k := hc.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hnk (by omega)) (by omega)
  let η : ℕ → ℤ := fun k => if ((c * k) / n) % 2 = 0 then 1 else -1
  let s : ℤ := if c % 2 = 0 then -1 else 1
  have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have h_η_symm : ∀ k, 1 ≤ k → k ≤ n - 1 → η (n - k) = s * η k := by
    intro k hk1 hk2
    have hnd := hdvd k hk1 hk2
    set q := (c * k) / n
    set r := (c * k) % n
    have hk_eq : c * k = q * n + r := by rw [mul_comm q n, Nat.div_add_mod]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hr2 : r ≤ n - 1 := by have := Nat.mod_lt (c * k) hn0; omega
    have hq_lt : q + 1 ≤ c := by
      have hck_lt : c * k < c * n := Nat.mul_lt_mul_of_pos_left (by omega) hc0
      have hqn_lt : q * n < c * n := by omega
      exact Nat.lt_of_mul_lt_mul_right hqn_lt
    have hsub_eq : c * (n - k) = (n - r) + (c - q - 1) * n := by
      have h1 : c * n = (c - q) * n + q * n := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (c - q) * n = (c - q - 1) * n + n := by
        have hsub : c - q = (c - q - 1) + 1 := by omega
        conv_lhs => rw [hsub, add_mul, one_mul]
      rw [Nat.mul_sub_left_distrib, hk_eq]
      omega
    have hdiv : (c * (n - k)) / n = c - q - 1 := by
      rw [hsub_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only [η, s]
    rw [hdiv]
    by_cases hc2 : c % 2 = 0 <;> by_cases hq2 : q % 2 = 0
    · rw [if_pos hc2, if_pos hq2, if_neg (by omega)]; ring
    · rw [if_pos hc2, if_neg hq2, if_pos (by omega)]; ring
    · rw [if_neg hc2, if_pos hq2, if_pos (by omega)]; ring
    · rw [if_neg hc2, if_neg hq2, if_neg (by omega)]; ring
  have h_η_double : ∀ i ∈ Icc 1 h,
      (η (2 * i) = 1 ↔ (c * i) % n ≤ h) ∧ (η (2 * i) = -1 ↔ h < (c * i) % n) := by
    intro i hi
    have hi_le : i ≤ h := (mem_Icc.mp hi).2
    set q := (c * i) / n
    set r := (c * i) % n
    have hi_eq : c * i = q * n + r := by rw [mul_comm q n, Nat.div_add_mod]
    have hr_lt : r < n := Nat.mod_lt (c * i) hn0
    have hdiv2 : (c * (2 * i)) / n = 2 * q + (if r ≤ h then 0 else 1) := by
      have h2ci : c * (2 * i) = 2 * (c * i) := by ring
      have hmul2 : (2 * q) * n = 2 * (q * n) := by ring
      split_ifs with hle
      · have h2i_eq : c * (2 * i) = 2 * r + (2 * q) * n := by rw [h2ci, hi_eq, hmul2]; ring
        rw [h2i_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
        omega
      · have h2i_eq : c * (2 * i) = (2 * r - n) + (2 * q + 1) * n := by
          have h1 : (2 * q + 1) * n = 2 * (q * n) + n := by ring
          rw [h2ci, hi_eq, h1]
          omega
        rw [h2i_eq, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt (by omega)]
        omega
    dsimp only [η]
    rw [hdiv2]
    by_cases hle : r ≤ h
    · rw [if_pos hle, if_pos (by omega)]
      exact ⟨by simp [hle], by simp; omega⟩
    · rw [if_neg hle, if_neg (by omega)]
      exact ⟨by simp; omega, by simp [show h < r by omega]⟩
  have h_η_R2 : ∀ i ∈ Icc 1 h,
      η (2 * i) = (if (R (2 * i) n) % 2 = 0 then 1 else s) * η (R (2 * i) n) := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hi2 : i ≤ h := (mem_Icc.mp hi).2
    by_cases h2i : 2 * i ≤ h
    · have hR : R (2 * i) n = 2 * i := R_eq_self (by omega) h_odd
      rw [hR, if_pos (by omega), one_mul]
    · have hR : R (2 * i) n = n - 2 * i := by
        unfold R
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hR_odd : (R (2 * i) n) % 2 = 1 := by omega
      have hsym := h_η_symm (2 * i) (by omega) (by omega)
      rw [hR, if_neg (by omega), hsym, ← mul_assoc, hs2, one_mul]
  -- Bijection on orderedPairs h for the RHS via u ↦ R (2 * u) n
  have hR2_mem : ∀ i ∈ Icc 1 h, R (2 * i) n ∈ Icc 1 h := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    rw [show h = (n - 1) / 2 by omega]
    apply R_mem_Icc h_odd hn0
    intro hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hd (by omega)) (by omega)
  have hR2_inj : Set.InjOn (fun i => R (2 * i) n) (Icc 1 h) := by
    intro i hi j hj hij
    rw [R_eq_iff_zmod hn0 h_odd] at hij
    have h2 : (2 : ZMod n) * ((i : ZMod n) - j) = 0 ∨ (2 : ZMod n) * ((i : ZMod n) + j) = 0 := by
      rcases hij with heq | heq <;> [left; right] <;> push_cast at heq <;> linear_combination heq
    have hcop2 : Nat.Coprime 2 n := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr h_odd
    have hu2 : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop2
    rcases h2 with hsub | hadd
    · have hsub' : (i : ZMod n) = j := sub_eq_zero.mp (hu2.mul_right_eq_zero.mp hsub)
      exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) h_odd (Or.inl hsub')
    · have hadd' : (i : ZMod n) = -j := eq_neg_of_add_eq_zero_left (hu2.mul_right_eq_zero.mp hadd)
      exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) h_odd (Or.inr hadd')
  have hR2_surj : ∀ u ∈ Icc 1 h, ∃ i ∈ Icc 1 h, R (2 * i) n = u := by
    have hcard : (Icc 1 h).image (fun i => R (2 * i) n) = Icc 1 h := by
      apply eq_of_subset_of_card_le
      · intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; exact hR2_mem i hi
      · rw [card_image_of_injOn hR2_inj]
    intro u hu; rw [← hcard] at hu; exact mem_image.mp hu
  let f2 : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if R (2 * ij.1) n < R (2 * ij.2) n then (R (2 * ij.1) n, R (2 * ij.2) n)
    else (R (2 * ij.2) n, R (2 * ij.1) n)
  have h_rhs_sum :
      (∑ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2)) =
        ∑ uv ∈ orderedPairs h,
          (if uv.1 % 2 = uv.2 % 2 then 1 else s) * (η uv.1 * η uv.2) := by
    refine Finset.sum_bij (fun ij _ => f2 ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hne : R (2 * ij.1) n ≠ R (2 * ij.2) n :=
        fun h => Nat.ne_of_lt hij.2.2 (hR2_inj hij.1 hij.2.1 h)
      dsimp only [f2]
      split_ifs with hlt
      · exact ⟨hR2_mem _ hij.1, hR2_mem _ hij.2.1, hlt⟩
      · exact ⟨hR2_mem _ hij.2.1, hR2_mem _ hij.1, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      dsimp only [f2] at heq
      split_ifs at heq with h1 h2
      · exact Prod.ext (hR2_inj hab.1 hcd.1 (congrArg Prod.fst heq))
          (hR2_inj hab.2.1 hcd.2.1 (congrArg Prod.snd heq))
      · have h12 := hR2_inj hab.1 hcd.2.1 (congrArg Prod.fst heq)
        have h21 := hR2_inj hab.2.1 hcd.1 (congrArg Prod.snd heq)
        omega
      · have h21 := hR2_inj hab.2.1 hcd.1 (congrArg Prod.fst heq)
        have h12 := hR2_inj hab.1 hcd.2.1 (congrArg Prod.snd heq)
        omega
      · exact Prod.ext (hR2_inj hab.1 hcd.1 (congrArg Prod.snd heq))
          (hR2_inj hab.2.1 hcd.2.1 (congrArg Prod.fst heq))
    · intro uv huv
      rw [mem_orderedPairs] at huv
      obtain ⟨i, hi, hfi⟩ := hR2_surj uv.1 huv.1
      obtain ⟨j, hj, hfj⟩ := hR2_surj uv.2 huv.2.1
      have hij_ne : i ≠ j := by rintro rfl; rw [hfi] at hfj; exact Nat.ne_of_lt huv.2.2 hfj
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · exact ⟨(i, j), mem_orderedPairs.mpr ⟨hi, hj, hij⟩,
          by dsimp only [f2]; rw [if_pos (by rw [hfi, hfj]; exact huv.2.2), hfi, hfj]⟩
      · exact ⟨(j, i), mem_orderedPairs.mpr ⟨hj, hi, hij⟩,
          by dsimp only [f2]; rw [if_neg (by rw [hfi, hfj]; exact not_lt_of_gt huv.2.2), hfi, hfj]⟩
    · intro ij hij
      rw [mem_orderedPairs] at hij
      rw [h_η_R2 ij.1 hij.1, h_η_R2 ij.2 hij.2.1]
      dsimp only [f2]
      by_cases hlt : R (2 * ij.1) n < R (2 * ij.2) n
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : (R (2 * ij.1) n) % 2 = 0 <;> by_cases h2 : (R (2 * ij.2) n) % 2 = 0
        · rw [if_pos h1, if_pos h2, if_pos (by omega)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_neg h2, if_pos (by omega)]
          calc (s * η (R (2 * ij.1) n)) * (s * η (R (2 * ij.2) n))
              = (s * s) * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by ring
            _ = 1 * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by rw [hs2]
      · simp only [hlt, ↓reduceIte]
        by_cases h1 : (R (2 * ij.1) n) % 2 = 0 <;> by_cases h2 : (R (2 * ij.2) n) % 2 = 0
        · rw [if_pos h1, if_pos h2, if_pos (by omega)]; ring
        · rw [if_pos h1, if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
        · rw [if_neg h1, if_neg h2, if_pos (by omega)]
          calc (s * η (R (2 * ij.1) n)) * (s * η (R (2 * ij.2) n))
              = (s * s) * (η (R (2 * ij.1) n) * η (R (2 * ij.2) n)) := by ring
            _ = 1 * (η (R (2 * ij.2) n) * η (R (2 * ij.1) n)) := by rw [hs2]; ring
  -- Bijection on orderedPairs h for the LHS via (i, j) ↦ sorted (j - i, R (j + i) n)
  let g1 : ℕ × ℕ → ℕ × ℕ := fun ij =>
    if ij.2 + ij.1 ≤ h then (ij.2 - ij.1, ij.2 + ij.1)
    else (min (ij.2 - ij.1) (n - (ij.2 + ij.1)), max (ij.2 - ij.1) (n - (ij.2 + ij.1)))
  have h_lhs_sum :
      (∑ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1)) =
        ∑ uv ∈ orderedPairs h,
          (if uv.1 % 2 = uv.2 % 2 then 1 else s) * (η uv.1 * η uv.2) := by
    refine Finset.sum_bij (fun ij _ => g1 ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [mem_orderedPairs] at hij ⊢
      have hi1 := (mem_Icc.mp hij.1).1
      have hi2 := (mem_Icc.mp hij.1).2
      have hj1 := (mem_Icc.mp hij.2.1).1
      have hj2 := (mem_Icc.mp hij.2.1).2
      have hij_lt := hij.2.2
      dsimp only [g1]
      split_ifs with hle
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, hle⟩, by omega⟩
      · have hne : ij.2 - ij.1 ≠ n - (ij.2 + ij.1) := by omega
        refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        omega
    · intro ab hab cd hcd heq
      rw [mem_orderedPairs] at hab hcd
      have ha1 := (mem_Icc.mp hab.1).1; have ha2 := (mem_Icc.mp hab.1).2
      have hb1 := (mem_Icc.mp hab.2.1).1; have hb2 := (mem_Icc.mp hab.2.1).2
      have hc1 := (mem_Icc.mp hcd.1).1; have hc2 := (mem_Icc.mp hcd.1).2
      have hd1 := (mem_Icc.mp hcd.2.1).1; have hd2 := (mem_Icc.mp hcd.2.1).2
      have hab_lt := hab.2.2; have hcd_lt := hcd.2.2
      dsimp only [g1] at heq
      split_ifs at heq with h1 h2
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        exact Prod.ext (by omega) (by omega)
      · exfalso
        have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        omega
      · exfalso
        have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        omega
      · have hf := congrArg Prod.fst heq
        have hs := congrArg Prod.snd heq
        dsimp only at hf hs
        have hsum_eq : min (ab.2 - ab.1) (n - (ab.2 + ab.1)) +
            max (ab.2 - ab.1) (n - (ab.2 + ab.1)) =
            min (cd.2 - cd.1) (n - (cd.2 + cd.1)) +
            max (cd.2 - cd.1) (n - (cd.2 + cd.1)) := by rw [hf, hs]
        rw [min_add_max, min_add_max] at hsum_eq
        rcases le_or_gt (ab.2 - ab.1) (n - (ab.2 + ab.1)) with hA | hA <;>
        rcases le_or_gt (cd.2 - cd.1) (n - (cd.2 + cd.1)) with hC | hC
        · rw [min_eq_left hA, min_eq_left hC] at hf
          rw [max_eq_right hA, max_eq_right hC] at hs
          exact Prod.ext (by omega) (by omega)
        · rw [min_eq_left hA, min_eq_right (le_of_lt hC)] at hf
          exfalso; omega
        · rw [min_eq_right (le_of_lt hA), min_eq_left hC] at hf
          exfalso; omega
        · rw [min_eq_right (le_of_lt hA), min_eq_right (le_of_lt hC)] at hf
          rw [max_eq_left (le_of_lt hA), max_eq_left (le_of_lt hC)] at hs
          exact Prod.ext (by omega) (by omega)
    · intro uv huv
      rw [mem_orderedPairs] at huv
      have hu1 := (mem_Icc.mp huv.1).1; have hu2 := (mem_Icc.mp huv.1).2
      have hv1 := (mem_Icc.mp huv.2.1).1; have hv2 := (mem_Icc.mp huv.2.1).2
      have huv_lt := huv.2.2
      by_cases hpar : uv.1 % 2 = uv.2 % 2
      · refine ⟨((uv.2 - uv.1) / 2, (uv.2 + uv.1) / 2), ?_, ?_⟩
        · rw [mem_orderedPairs]
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · dsimp only [g1]
          rw [if_pos (by omega)]
          ext <;> dsimp only <;> omega
      · refine ⟨((n - uv.2 - uv.1) / 2, (n - uv.2 + uv.1) / 2), ?_, ?_⟩
        · rw [mem_orderedPairs]
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · dsimp only [g1]
          rw [if_neg (by omega)]
          have hd1 : (n - uv.2 + uv.1) / 2 - (n - uv.2 - uv.1) / 2 = uv.1 := by omega
          have hd2 : n - ((n - uv.2 + uv.1) / 2 + (n - uv.2 - uv.1) / 2) = uv.2 := by omega
          rw [hd1, hd2, min_eq_left (le_of_lt huv_lt), max_eq_right (le_of_lt huv_lt)]
    · intro ij hij
      rw [mem_orderedPairs] at hij
      have hi1 := (mem_Icc.mp hij.1).1; have hi2 := (mem_Icc.mp hij.1).2
      have hj1 := (mem_Icc.mp hij.2.1).1; have hj2 := (mem_Icc.mp hij.2.1).2
      have hij_lt := hij.2.2
      dsimp only [g1]
      by_cases hle : ij.2 + ij.1 ≤ h
      · simp only [hle, ↓reduceIte]
        rw [if_pos (by omega)]
        ring
      · simp only [hle, ↓reduceIte]
        have hne_par : (min (ij.2 - ij.1) (n - (ij.2 + ij.1))) % 2 ≠
            (max (ij.2 - ij.1) (n - (ij.2 + ij.1))) % 2 := by
          rcases le_total (ij.2 - ij.1) (n - (ij.2 + ij.1)) with h1 | h1
          · rw [min_eq_left h1, max_eq_right h1]; omega
          · rw [min_eq_right h1, max_eq_left h1]; omega
        rw [if_neg hne_par]
        have hsym := h_η_symm (n - (ij.2 + ij.1)) (by omega) (by omega)
        rw [show n - (n - (ij.2 + ij.1)) = ij.2 + ij.1 by omega] at hsym
        rw [hsym]
        rcases le_total (ij.2 - ij.1) (n - (ij.2 + ij.1)) with h1 | h1
        · rw [min_eq_left h1, max_eq_right h1]; ring
        · rw [min_eq_right h1, max_eq_left h1]; ring
  have h_sum_eq :
      (∑ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1)) =
        ∑ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2) :=
    h_lhs_sum.trans h_rhs_sum.symm
  -- Convert sum equality of {-1, 1} values into equality of counts of -1 terms
  have h_pm_count : ∀ (f : ℕ × ℕ → ℤ),
      (∀ x ∈ orderedPairs h, f x = 1 ∨ f x = -1) →
      (∑ x ∈ orderedPairs h, f x) =
        ((orderedPairs h).card : ℤ) - 2 * (((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by
    intro f hf
    have hsplit := Finset.sum_filter_add_sum_filter_not (orderedPairs h) (fun x => f x = -1) f
    have h1 : (∑ x ∈ (orderedPairs h).filter (fun x => f x = -1), f x) =
        -(((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by
      calc ∑ x ∈ (orderedPairs h).filter (fun x => f x = -1), f x
          = ∑ _ ∈ (orderedPairs h).filter (fun x => f x = -1), (-1 : ℤ) :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = -(((orderedPairs h).filter (fun x => f x = -1)).card : ℤ) := by simp
    have h2 : (∑ x ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), f x) =
        (((orderedPairs h).filter (fun x => ¬ f x = -1)).card : ℤ) := by
      calc ∑ x ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), f x
          = ∑ _ ∈ (orderedPairs h).filter (fun x => ¬ f x = -1), (1 : ℤ) := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              rcases Finset.mem_filter.mp hx with ⟨hx0, hne⟩
              rcases hf x hx0 with hpos | hneg
              · exact hpos
              · exact absurd hneg hne
        _ = (((orderedPairs h).filter (fun x => ¬ f x = -1)).card : ℤ) := by simp
    have hcard := Finset.card_filter_add_card_filter_not (fun x => f x = -1) (s := orderedPairs h)
    omega
  have hL_pm : ∀ ij ∈ orderedPairs h, η (ij.2 + ij.1) * η (ij.2 - ij.1) = 1 ∨
      η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1 := by
    intro ij _
    dsimp only [η]
    split_ifs <;> norm_num
  have hR_pm : ∀ ij ∈ orderedPairs h, η (2 * ij.1) * η (2 * ij.2) = 1 ∨
      η (2 * ij.1) * η (2 * ij.2) = -1 := by
    intro ij _
    dsimp only [η]
    split_ifs <;> norm_num
  rw [h_pm_count _ hL_pm, h_pm_count _ hR_pm] at h_sum_eq
  have hcard_eq : ((orderedPairs h).filter (fun ij => η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1)).card =
      ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card := by omega
  have h_lhs_card :
      ((orderedPairs h).filter (fun ij => η (ij.2 + ij.1) * η (ij.2 - ij.1) = -1)).card =
        invCount h (fun i => R (c * i) n) := by
    rw [invCount_eq_filter_orderedPairs]
    congr 1
    ext ij
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hij, hcond⟩ <;> refine ⟨hij, ?_⟩
    · rw [mem_orderedPairs] at hij
      rw [R_mul_lt_iff_floor_parity hn hc (mem_Icc.mp hij.1).1 hij.2.2 (mem_Icc.mp hij.2.1).2]
      dsimp only [η] at hcond
      split_ifs at hcond with h1 h2 <;> norm_num at hcond <;> omega
    · rw [mem_orderedPairs] at hij
      rw [R_mul_lt_iff_floor_parity hn hc (mem_Icc.mp hij.1).1 hij.2.2 (mem_Icc.mp hij.2.1).2] at hcond
      dsimp only [η]
      split_ifs with h1 h2 <;> omega
  have h_rhs_card :
      ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card =
        ((Icc 1 h).filter (fun i => (c * i) % n ≤ h)).card *
        ((Icc 1 h).filter (fun i => h < (c * i) % n)).card := by
    let Sp := (Icc 1 h).filter (fun i => (c * i) % n ≤ h)
    let Sm := (Icc 1 h).filter (fun i => h < (c * i) % n)
    have hbij : ((orderedPairs h).filter (fun ij => η (2 * ij.1) * η (2 * ij.2) = -1)).card =
        (Sp ×ˢ Sm).card := by
      refine Finset.card_bij (fun ij _ => if (c * ij.1) % n ≤ h then (ij.1, ij.2) else (ij.2, ij.1))
        ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨hi, hj, hij⟩, hneg⟩
        have hdi := h_η_double ij.1 hi
        have hdj := h_η_double ij.2 hj
        dsimp only [Sp, Sm]
        rw [Finset.mem_product]
        by_cases hci : (c * ij.1) % n ≤ h
        · rw [if_pos hci]
          have h1 : η (2 * ij.1) = 1 := hdi.1.mpr hci
          have h2 : η (2 * ij.2) = -1 := by rw [h1, one_mul] at hneg; exact hneg
          exact ⟨Finset.mem_filter.mpr ⟨hi, hci⟩, Finset.mem_filter.mpr ⟨hj, hdj.2.mp h2⟩⟩
        · rw [if_neg hci]
          have h1 : η (2 * ij.1) = -1 := hdi.2.mpr (by omega)
          have h2 : η (2 * ij.2) = 1 := by
            rw [h1] at hneg
            linear_combination -hneg
          exact ⟨Finset.mem_filter.mpr ⟨hj, hdj.1.mp h2⟩, Finset.mem_filter.mpr ⟨hi, by dsimp only; omega⟩⟩
      · intro ab hab cd hcd heq
        rw [Finset.mem_filter, mem_orderedPairs] at hab hcd
        split_ifs at heq with h1 h2
        · exact heq
        · have hf := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          dsimp only at hf hs
          omega
        · have hf := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          dsimp only at hf hs
          omega
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro xy hxy
        rw [Finset.mem_product] at hxy
        rcases hxy with ⟨hx, hy⟩
        rw [Finset.mem_filter] at hx hy
        have hne : xy.1 ≠ xy.2 := by intro h; rw [h] at hx; omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine ⟨(xy.1, xy.2), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedPairs]
            exact ⟨⟨hx.1, hy.1, hlt⟩,
              by rw [(h_η_double xy.1 hx.1).1.mpr hx.2, (h_η_double xy.2 hy.1).2.mpr hy.2]; norm_num⟩
          · simp only [hx.2, ↓reduceIte]
        · refine ⟨(xy.2, xy.1), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_orderedPairs]
            exact ⟨⟨hy.1, hx.1, hlt⟩,
              by rw [(h_η_double xy.2 hy.1).2.mpr hy.2, (h_η_double xy.1 hx.1).1.mpr hx.2]; norm_num⟩
          · have hnot : ¬ (c * xy.2) % n ≤ h := by omega
            simp only [hnot, ↓reduceIte]
    rw [hbij, Finset.card_product]
  rw [← h_lhs_card, ← h_rhs_card, hcard_eq]

/-! ## Case p ≡ 5 (mod 8) and shared `φ` involution machinery -/

lemma exists_nat_sq_eq_neg_one {p : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ (p - 1) / 2 ∧ (a : ZMod p) ^ 2 = -1 ∧ Nat.Coprime a p := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hz_sq : z ^ 2 = -1 := by rw [sq, ← hz]
  have hz_ne0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hz_sq
    have h10 : (-1 : ZMod p) ≠ 0 := by
      intro hneg
      have : (1 : ZMod p) = 0 := neg_eq_zero.mp hneg
      exact one_ne_zero this
    exact h10 hz_sq.symm
  have hz_dvd : ¬ p ∣ z.val := by
    intro hd
    rw [← ZMod.natCast_eq_zero_iff] at hd
    simp only [ZMod.natCast_zmod_val] at hd
    exact hz_ne0 hd
  refine ⟨R z.val p, R_pos hz_dvd hp0, R_le_half hp_odd hp0, ?_, ?_⟩
  · have hRz := R_zmod_eq (k := z.val) hp0
    simp only [ZMod.natCast_zmod_val] at hRz
    rcases hRz with h | h <;> rw [h]
    · exact hz_sq
    · rw [neg_sq]; exact hz_sq
  · have hlt : R z.val p < p := by have := R_le_half (k := z.val) hp_odd hp0; omega
    have hpos : 0 < R z.val p := R_pos hz_dvd hp0
    exact (Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)))

lemma inv_R_a_eq_sq {p a : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1)
    (ha_cop : Nat.Coprime a p) (ha_sq : (a : ZMod p) ^ 2 = -1) :
    invCount ((p - 1) / 2) (fun i => R (a * i) p) = ((p - 1) / 4) ^ 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
  let h := (p - 1) / 2
  let m := (p - 1) / 4
  have hh : h = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hpos : 0 < h := by omega
  have hn : p = 2 * h + 1 := by omega
  let φ : ℕ → ℕ := fun i => R (a * i) p
  let Sp := (Icc 1 h).filter (fun i => (a * i) % p ≤ h)
  let Sm := (Icc 1 h).filter (fun i => h < (a * i) % p)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi : p ∣ i := ha_cop.symm.dvd_of_dvd_mul_left hd
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]
      exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have h_swap : ∀ i ∈ Icc 1 h, (i ∈ Sp ↔ φ i ∈ Sm) := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    have hnd : ¬ p ∣ a * i := by
      intro hd
      have := ha_cop.symm.dvd_of_dvd_mul_left hd
      exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
    have hnd2 : ¬ p ∣ a * φ i := by
      intro hd
      have := ha_cop.symm.dvd_of_dvd_mul_left hd
      have h1 := (mem_Icc.mp (hφ_mem i hi)).1
      have h2 := (mem_Icc.mp (hφ_mem i hi)).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
    dsimp only [Sp, Sm]
    rw [Finset.mem_filter, Finset.mem_filter]
    have hphi_mem := hφ_mem i hi
    constructor
    · intro ⟨_, hle⟩
      refine ⟨hphi_mem, ?_⟩
      have hφ_eq : φ i = (a * i) % p := by
        dsimp only [φ, R]
        exact min_eq_left (by omega)
      have hmod : (((a * φ i) % p : ℕ) : ZMod p) = -(i : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, hφ_eq, ZMod.natCast_mod, Nat.cast_mul,
          ← mul_assoc, ← sq, ha_sq]
        ring
      have hsum : (((a * φ i) % p + i : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, hmod, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at hsum
      have hlt : (a * φ i) % p + i < 2 * p := by
        have := Nat.mod_lt (a * φ i) hp0; omega
      have hpos_m : 0 < (a * φ i) % p :=
        Nat.pos_of_ne_zero (fun h0 => hnd2 (Nat.dvd_of_mod_eq_zero h0))
      have heq : (a * φ i) % p + i = p := by
        rcases hsum with ⟨k, hk⟩
        have hk1 : k = 1 := by
          by_contra hne
          have h0_or_ge2 : k = 0 ∨ 2 ≤ k := by omega
          rcases h0_or_ge2 with rfl | hk2
          · omega
          · have h2p : 2 * p ≤ p * k := by rw [mul_comm 2 p]; exact Nat.mul_le_mul_left p hk2
            omega
        rw [hk1, mul_one] at hk
        exact hk
      omega
    · intro ⟨_, hlt⟩
      refine ⟨hi, ?_⟩
      by_contra hnot
      have hgt : h < (a * i) % p := by omega
      have hφ_eq : φ i = p - (a * i) % p := by
        dsimp only [φ, R]
        exact min_eq_right (by omega)
      have hmod : (((a * φ i) % p : ℕ) : ZMod p) = (i : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, hφ_eq, Nat.cast_sub (le_of_lt (Nat.mod_lt (a * i) hp0)),
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul]
        linear_combination -(i : ZMod p) * ha_sq
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp0), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
  have hSp_eq_Sm : Sp.card = Sm.card := by
    refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
    · intro i hi; exact (h_swap i (Finset.mem_filter.mp hi).1).mp hi
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).1
      have hj' := (Finset.mem_filter.mp hj).1
      rw [← hφ_invol i hi', ← hφ_invol j hj', hij]
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).1
      refine ⟨φ y, (h_swap (φ y) (hφ_mem y hy')).mpr ?_, hφ_invol y hy'⟩
      rwa [hφ_invol y hy']
  have hsum_card : Sp.card + Sm.card = h := by
    have := Finset.card_filter_add_card_filter_not (fun i => (a * i) % p ≤ h) (s := Icc 1 h)
    have hsm : (Icc 1 h).filter (fun i => ¬ (a * i) % p ≤ h) = Sm := by
      ext i; simp only [Sm, Finset.mem_filter, not_le]
    rw [hsm] at this
    simpa [Nat.card_Icc] using this
  have hm_eq : Sp.card = m ∧ Sm.card = m := by omega
  rw [inv_R_eq_mul p h a hn hpos ha_cop, hm_eq.1, hm_eq.2, sq]

lemma crossings_mod_two {p a : ℕ} (hp_prime : p.Prime) (hp1 : p % 4 = 1)
    (ha_cop : Nat.Coprime a p) (ha_sq : (a : ZMod p) ^ 2 = -1) :
    let h := (p - 1) / 2
    let m := (p - 1) / 4
    let φ := fun i => R (a * i) p
    let Reps := (Icc 1 h).filter (fun i => i < φ i)
    ((Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 =
      (m * (m - 1) / 2) % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set φ : ℕ → ℕ := fun i => R (a * i) p
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have := ha_cop.symm.dvd_of_dvd_mul_left hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]
      exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hp2 : p ≠ 2 := by omega
    rcases hz with h1 | h1
    · have ha1 : (a : ZMod p) = 1 := by
        apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1, one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
    · have ha1 : (a : ZMod p) = -1 := by
        apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1, neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
  have hReps_card : Reps.card = m := by
    let Reps' := (Icc 1 h).filter (fun i => φ i < i)
    have hbij : Reps.card = Reps'.card := by
      refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hφ_mem i hi.1, by rw [hφ_invol i hi.1]; exact hi.2⟩
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        rw [← hφ_invol i hi.1, ← hφ_invol j hj.1, hij]
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨φ y, Finset.mem_filter.mpr ⟨hφ_mem y hy.1, ?_⟩, hφ_invol y hy.1⟩
        rw [hφ_invol y hy.1]; exact hy.2
    have hdisj : Disjoint Reps Reps' := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_filter] at hi hi'
      omega
    have hunion : Reps ∪ Reps' = Icc 1 h := by
      ext i
      simp only [Reps, Reps', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases lt_or_gt_of_ne (hφ_ne i hi).symm with hlt | hlt
        · left; exact ⟨hi, hlt⟩
        · right; exact ⟨hi, hlt⟩
    have hsum : Reps.card + Reps'.card = h := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    omega
  -- Partition orderedPairs h into intra-orbit (m) and inter-orbit over Reps x Reps (x < y)
  let rep : ℕ → ℕ := fun u => if u < φ u then u else φ u
  have h_rep_mem : ∀ u ∈ Icc 1 h, rep u ∈ Reps := by
    intro u hu
    dsimp only [rep, Reps]
    rw [Finset.mem_filter]
    by_cases hlt : u < φ u
    · rw [if_pos hlt]; exact ⟨hu, hlt⟩
    · rw [if_neg hlt]
      have hne := hφ_ne u hu
      exact ⟨hφ_mem u hu, by rw [hφ_invol u hu]; omega⟩
  have h_rep_eq_cases : ∀ u ∈ Icc 1 h, rep u = u ∨ rep u = φ u := by
    intro u hu
    dsimp only [rep]
    split_ifs <;> tauto
  have h_eq_rep_iff : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h → u < v →
      (rep u = rep v ↔ v = φ u) := by
    intro u v hu hv huv
    have hu1 := h_rep_eq_cases u hu
    have hv1 := h_rep_eq_cases v hv
    constructor
    · intro heq
      dsimp only [rep] at heq
      split_ifs at heq with h1 h2
      · omega
      · rw [heq, hφ_invol v hv]
      · exact heq.symm
      · have hφu := hφ_invol u hu
        have hφv := hφ_invol v hv
        rw [← hφu, ← hφv, heq] at huv
        omega
    · rintro rfl
      dsimp only [rep]
      by_cases h1 : u < φ u
      · rw [if_pos h1, if_neg (by rw [hφ_invol u hu]; omega), hφ_invol u hu]
      · have h2 : φ u < u := lt_of_le_of_ne (le_of_not_gt h1) (hφ_ne u hu)
        rw [if_neg h1, if_pos (by rw [hφ_invol u hu]; exact h2)]
  let Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  let Nest := Rpairs.filter (fun xy => φ xy.2 < φ xy.1)
  let Cross := Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)
  let invs := (orderedPairs h).filter (fun ij => φ ij.2 < φ ij.1)
  let invs_intra := invs.filter (fun ij => ij.2 = φ ij.1)
  let invs_inter := invs.filter (fun ij => ij.2 ≠ φ ij.1)
  have h_invs_split : invs.card = invs_intra.card + invs_inter.card := by
    have hdisj : Disjoint invs_intra invs_inter := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : invs_intra ∪ invs_inter = invs := by
      ext ij
      simp only [invs_intra, invs_inter, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h_intra_card : invs_intra.card = m := by
    rw [← hReps_card]
    refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
      rcases hij with ⟨⟨⟨hi, _, hlt⟩, _⟩, heq⟩
      rw [Finset.mem_filter]
      exact ⟨hi, by rw [← heq]; exact hlt⟩
    · intro ab hab cd hcd heq
      rw [Finset.mem_filter] at hab hcd
      exact Prod.ext heq (by rw [hab.2, hcd.2, heq])
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨(x, φ x), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs]
      exact ⟨⟨⟨hx.1, hφ_mem x hx.1, hx.2⟩, by rw [hφ_invol x hx.1]; exact hx.2⟩, rfl⟩
  let proj : ℕ × ℕ → ℕ × ℕ := fun ij => (min (rep ij.1) (rep ij.2), max (rep ij.1) (rep ij.2))
  have h_proj_mem : ∀ ij ∈ invs_inter, proj ij ∈ Rpairs := by
    intro ij hij
    rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
    rcases hij with ⟨⟨⟨hi, hj, hij⟩, _⟩, hne⟩
    have hne_rep : rep ij.1 ≠ rep ij.2 := by
      intro heq
      exact hne ((h_eq_rep_iff ij.1 ij.2 hi hj hij).mp heq)
    dsimp only [proj, Rpairs]
    rw [Finset.mem_filter, Finset.mem_product]
    rcases lt_or_gt_of_ne hne_rep with hlt | hlt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.1 hi, h_rep_mem ij.2 hj⟩, hlt⟩
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.2 hj, h_rep_mem ij.1 hi⟩, hlt⟩
  have h_fiber_card : ∀ xy ∈ Rpairs,
      (invs_inter.filter (fun ij => proj ij = xy)).card =
        (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) := by
    intro xy hxy
    dsimp only [Rpairs] at hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mem := hx.1; have hx_lt := hx.2
    have hy_mem := hy.1; have hy_lt := hy.2
    have hφx_mem := hφ_mem xy.1 hx_mem
    have hφy_mem := hφ_mem xy.2 hy_mem
    have hφx_ne_x := hφ_ne xy.1 hx_mem
    have hφy_ne_y := hφ_ne xy.2 hy_mem
    have hφ_ne_xy : φ xy.1 ≠ φ xy.2 := fun h => Nat.ne_of_lt hxy_lt (by rw [← hφ_invol xy.1 hx_mem, ← hφ_invol xy.2 hy_mem, h])
    have hφx_ne_y : φ xy.1 ≠ xy.2 := fun h => by rw [← h] at hy_lt; rw [hφ_invol xy.1 hx_mem] at hy_lt; omega
    have hφy_ne_x : φ xy.2 ≠ xy.1 := fun h => by omega
    have h_elem : ∀ ij, ij ∈ invs_inter.filter (fun ij => proj ij = xy) ↔
        ij ∈ invs_inter ∧
        ((ij = (xy.1, xy.2)) ∨ (ij = (xy.1, φ xy.2)) ∨
         (ij = (xy.2, φ xy.1)) ∨ (ij = (φ xy.1, xy.2)) ∨
         (ij = (φ xy.1, φ xy.2)) ∨ (ij = (φ xy.2, φ xy.1))) := by
      intro ij
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hij, hproj⟩
        refine ⟨hij, ?_⟩
        rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨⟨hi, hj, hij_lt⟩, _⟩, _⟩
        have h1 : rep ij.1 = xy.1 ∧ rep ij.2 = xy.2 ∨ rep ij.1 = xy.2 ∧ rep ij.2 = xy.1 := by
          dsimp only [proj] at hproj
          rcases le_total (rep ij.1) (rep ij.2) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hproj
            left; exact ⟨congrArg Prod.fst hproj, congrArg Prod.snd hproj⟩
          · rw [min_eq_right hle, max_eq_left hle] at hproj
            right; exact ⟨congrArg Prod.snd hproj, congrArg Prod.fst hproj⟩
        have h_in_pair : ∀ u x, u ∈ Icc 1 h → x ∈ Reps → rep u = x → u = x ∨ u = φ x := by
          intro u x hu hx' hru
          rw [Finset.mem_filter] at hx'
          rcases h_rep_eq_cases u hu with h | h
          · left; rw [← hru, h]
          · right; rw [← hru, h, hφ_invol u hu]
        rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · have hu := h_in_pair ij.1 xy.1 hi (Finset.mem_filter.mpr hx) r1
          have hv := h_in_pair ij.2 xy.2 hj (Finset.mem_filter.mpr hy) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · left; exact Prod.ext hu hv
          · right; left; exact Prod.ext hu hv
          · right; right; right; left; exact Prod.ext hu hv
          · right; right; right; right; left; exact Prod.ext hu hv
        · have hu := h_in_pair ij.1 xy.2 hi (Finset.mem_filter.mpr hy) r1
          have hv := h_in_pair ij.2 xy.1 hj (Finset.mem_filter.mpr hx) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; left; exact Prod.ext hu hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; right; right; right; exact Prod.ext hu hv
      · rintro ⟨hij, hcases⟩
        refine ⟨hij, ?_⟩
        have hrx : rep xy.1 = xy.1 := by dsimp only [rep]; rw [if_pos hx_lt]
        have hry : rep xy.2 = xy.2 := by dsimp only [rep]; rw [if_pos hy_lt]
        have hrφx : rep (φ xy.1) = xy.1 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.1 hx_mem]; omega), hφ_invol xy.1 hx_mem]
        have hrφy : rep (φ xy.2) = xy.2 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.2 hy_mem]; omega), hφ_invol xy.2 hy_mem]
        dsimp only [proj]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hrx, hry, hrφx, hrφy]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
    have h_mem_invs : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
        ((u, v) ∈ invs_inter ↔ u < v ∧ φ v < φ u ∧ v ≠ φ u) := by
      intro u v hu hv
      simp only [invs_inter, invs, Finset.mem_filter, mem_orderedPairs]
      tauto
    by_cases hnest : φ xy.2 < φ xy.1
    · rw [if_pos hnest]
      have hset : invs_inter.filter (fun ij => proj ij = xy) =
          {(xy.1, xy.2), (xy.1, φ xy.2), (xy.2, φ xy.1), (φ xy.2, φ xy.1)} := by
        ext ij
        rw [h_elem ij]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · left; rfl
          · right; left; rfl
          · right; right; left; rfl
          · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
          · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
          · right; right; right; rfl
        · rintro (rfl | rfl | rfl | rfl)
          · refine ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hnest, hφx_ne_y.symm⟩, Or.inl rfl⟩
          · refine ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩
            · rw [hφ_invol xy.2 hy_mem]; omega
            · exact hφ_ne_xy.symm
          · refine ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨by omega, ?_, hφ_ne_xy⟩, Or.inr (Or.inr (Or.inl rfl))⟩
            · rw [hφ_invol xy.1 hx_mem]; omega
          · refine ⟨(h_mem_invs _ _ hφy_mem hφx_mem).mpr ⟨hnest, ?_, ?_⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
            · rw [hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem]; exact hxy_lt
            · rw [hφ_invol xy.2 hy_mem]; exact hφx_ne_y
      rw [hset]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_singleton]
    · rw [if_neg hnest]
      have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
      by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
      · rw [if_pos hcross]
        have hset : invs_inter.filter (fun ij => proj ij = xy) =
            {(xy.1, φ xy.2), (xy.2, φ xy.1)} := by
          ext ij
          rw [h_elem ij]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
            · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
            · left; rfl
            · right; rfl
            · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
            · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
            · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
          · rintro (rfl | rfl)
            · refine ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, ?_, ?_⟩, Or.inr (Or.inl rfl)⟩
              · rw [hφ_invol xy.2 hy_mem]; exact hcross.1
              · exact hφ_ne_xy.symm
            · refine ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨hcross.1, ?_, hφ_ne_xy⟩, Or.inr (Or.inr (Or.inl rfl))⟩
              · rw [hφ_invol xy.1 hx_mem]; omega
        rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
      · rw [if_neg hcross]
        have hdisj : φ xy.1 < xy.2 := by
          have : φ xy.1 ≠ xy.2 := hφx_ne_y
          omega
        have hset : invs_inter.filter (fun ij => proj ij = xy) = ∅ := by
          ext ij
          simp only [Finset.notMem_empty, iff_false]
          intro h
          rw [h_elem ij] at h
          rcases h with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hx_mem hφy_mem, hφ_invol xy.2 hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hy_mem hφx_mem] at hij; omega
          · rw [h_mem_invs _ _ hφx_mem hy_mem, hφ_invol xy.1 hx_mem] at hij; omega
          · rw [h_mem_invs _ _ hφx_mem hφy_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
          · rw [h_mem_invs _ _ hφy_mem hφx_mem, hφ_invol xy.1 hx_mem, hφ_invol xy.2 hy_mem] at hij; omega
        rw [hset, Finset.card_empty]
  have h_inter_eq : invs_inter.card = 4 * Nest.card + 2 * Cross.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Rpairs) (fun ij hij => h_proj_mem ij hij)]
    have hsum_congr : (∑ xy ∈ Rpairs, (invs_inter.filter (fun ij => proj ij = xy)).card) =
        ∑ xy ∈ Rpairs, (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) :=
      Finset.sum_congr rfl h_fiber_card
    rw [hsum_congr]
    have hsplit_ite : ∀ xy ∈ Rpairs,
        (if φ xy.2 < φ xy.1 then 4 else if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) =
          (if φ xy.2 < φ xy.1 then 4 else 0) +
          (if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0) := by
      intro xy _
      by_cases h1 : φ xy.2 < φ xy.1
      · simp only [h1, ↓reduceIte]; rw [if_neg (by omega)]
      · simp only [h1, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hsplit_ite, Finset.sum_add_distrib]
    have h4 : (∑ xy ∈ Rpairs, (if φ xy.2 < φ xy.1 then 4 else 0)) = 4 * Nest.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ xy ∈ Rpairs, (if xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 2 else 0)) = 2 * Cross.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h4, h2]
  have h_inv_split : invCount h φ = m + 4 * Nest.card + 2 * Cross.card := by
    rw [invCount_eq_filter_orderedPairs]
    change invs.card = _
    rw [h_invs_split, h_intra_card, h_inter_eq]
    ring
  rw [inv_R_a_eq_sq hp_prime hp1 ha_cop ha_sq] at h_inv_split
  change m ^ 2 = m + 4 * Nest.card + 2 * Cross.card at h_inv_split
  have hm_sq : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m - 1), by rw [hk]; ring⟩
      · exact ⟨m * k, by rw [hk, show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
    exact (Nat.mul_div_cancel' heven).symm
  have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
  have h_m_le : m ≤ m ^ 2 := by
    have hm1 : 1 ≤ m := by omega
    nlinarith
  have h_2cross : 2 * Cross.card + 4 * Nest.card = 2 * (m * (m - 1) / 2) := by
    have hm2 : m ^ 2 - m = m * (m - 1) := by
      zify [show 1 ≤ m by omega, h_m_le]
      ring
    have hsub : 2 * Cross.card + 4 * Nest.card = m ^ 2 - m := by omega
    conv_lhs => rw [hsub, hm2, hm_sq]
  have h_cross_eq : Cross.card + 2 * Nest.card = m * (m - 1) / 2 := by omega
  have h_cross_mod : Cross.card % 2 = (Cross.card + 2 * Nest.card) % 2 := by omega
  have hCross_eq : Cross = (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) := by
    ext xy; simp only [Cross, Rpairs, Finset.mem_filter]; tauto
  dsimp only
  rw [← hCross_eq, h_cross_mod, h_cross_eq]

lemma invCount_eq_mod_two_of_phi_inv (h : ℕ) (φ f : ℕ → ℕ)
    (hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h)
    (hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i)
    (hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i)
    (hf_inv : ∀ i ∈ Icc 1 h, f (φ i) = f i) :
    let Reps := (Icc 1 h).filter (fun i => i < φ i)
    let Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
    invCount h f % 2 =
      (Rpairs.filter (fun xy => f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 := by
  dsimp only
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  let rep : ℕ → ℕ := fun u => if u < φ u then u else φ u
  have h_rep_mem : ∀ u ∈ Icc 1 h, rep u ∈ Reps := by
    intro u hu
    dsimp only [rep, Reps]
    rw [Finset.mem_filter]
    by_cases hlt : u < φ u
    · rw [if_pos hlt]; exact ⟨hu, hlt⟩
    · rw [if_neg hlt]
      have hne := hφ_ne u hu
      exact ⟨hφ_mem u hu, by rw [hφ_invol u hu]; omega⟩
  have h_rep_eq_cases : ∀ u ∈ Icc 1 h, rep u = u ∨ rep u = φ u := by
    intro u hu; dsimp only [rep]; split_ifs <;> tauto
  have h_eq_rep_iff : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h → u < v → (rep u = rep v ↔ v = φ u) := by
    intro u v hu hv huv
    constructor
    · intro heq
      dsimp only [rep] at heq
      split_ifs at heq with h1 h2
      · omega
      · rw [heq, hφ_invol v hv]
      · exact heq.symm
      · have hφu := hφ_invol u hu
        have hφv := hφ_invol v hv
        rw [← hφu, ← hφv, heq] at huv
        omega
    · rintro rfl
      dsimp only [rep]
      by_cases h1 : u < φ u
      · rw [if_pos h1, if_neg (by rw [hφ_invol u hu]; omega), hφ_invol u hu]
      · have h2 : φ u < u := lt_of_le_of_ne (le_of_not_gt h1) (hφ_ne u hu)
        rw [if_neg h1, if_pos (by rw [hφ_invol u hu]; exact h2)]
  let invs := (orderedPairs h).filter (fun ij => f ij.2 < f ij.1)
  let proj : ℕ × ℕ → ℕ × ℕ := fun ij => (min (rep ij.1) (rep ij.2), max (rep ij.1) (rep ij.2))
  have h_proj_mem : ∀ ij ∈ invs, proj ij ∈ Rpairs := by
    intro ij hij
    rw [Finset.mem_filter, mem_orderedPairs] at hij
    rcases hij with ⟨⟨hi, hj, hij⟩, hflt⟩
    have hne : ij.2 ≠ φ ij.1 := by
      intro heq
      rw [heq, hf_inv ij.1 hi] at hflt
      omega
    have hne_rep : rep ij.1 ≠ rep ij.2 := fun h => hne ((h_eq_rep_iff ij.1 ij.2 hi hj hij).mp h)
    dsimp only [proj, Rpairs]
    rw [Finset.mem_filter, Finset.mem_product]
    rcases lt_or_gt_of_ne hne_rep with hlt | hlt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.1 hi, h_rep_mem ij.2 hj⟩, hlt⟩
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      exact ⟨⟨h_rep_mem ij.2 hj, h_rep_mem ij.1 hi⟩, hlt⟩
  have h_fiber_mod : ∀ xy ∈ Rpairs,
      (invs.filter (fun ij => proj ij = xy)).card % 2 =
        if f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 1 else 0 := by
    intro xy hxy
    dsimp only [Rpairs] at hxy
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    have hx_mem := hx.1; have hx_lt := hx.2
    have hy_mem := hy.1; have hy_lt := hy.2
    have hφx_mem := hφ_mem xy.1 hx_mem
    have hφy_mem := hφ_mem xy.2 hy_mem
    have hφx_ne_x := hφ_ne xy.1 hx_mem
    have hφy_ne_y := hφ_ne xy.2 hy_mem
    have hφ_ne_xy : φ xy.1 ≠ φ xy.2 :=
      fun h => Nat.ne_of_lt hxy_lt (by rw [← hφ_invol xy.1 hx_mem, ← hφ_invol xy.2 hy_mem, h])
    have hφx_ne_y : φ xy.1 ≠ xy.2 :=
      fun h => by rw [← h] at hy_lt; rw [hφ_invol xy.1 hx_mem] at hy_lt; omega
    have hφy_ne_x : φ xy.2 ≠ xy.1 := fun h => by omega
    have hfx : f (φ xy.1) = f xy.1 := hf_inv xy.1 hx_mem
    have hfy : f (φ xy.2) = f xy.2 := hf_inv xy.2 hy_mem
    have h_elem : ∀ ij, ij ∈ invs.filter (fun ij => proj ij = xy) ↔
        ij ∈ invs ∧
        ((ij = (xy.1, xy.2)) ∨ (ij = (xy.1, φ xy.2)) ∨
         (ij = (xy.2, φ xy.1)) ∨ (ij = (φ xy.1, xy.2)) ∨
         (ij = (φ xy.1, φ xy.2)) ∨ (ij = (φ xy.2, φ xy.1))) := by
      intro ij
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hij, hproj⟩
        refine ⟨hij, ?_⟩
        rw [Finset.mem_filter, mem_orderedPairs] at hij
        rcases hij with ⟨⟨hi, hj, hij_lt⟩, _⟩
        have h1 : rep ij.1 = xy.1 ∧ rep ij.2 = xy.2 ∨ rep ij.1 = xy.2 ∧ rep ij.2 = xy.1 := by
          dsimp only [proj] at hproj
          rcases le_total (rep ij.1) (rep ij.2) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hproj
            left; exact ⟨congrArg Prod.fst hproj, congrArg Prod.snd hproj⟩
          · rw [min_eq_right hle, max_eq_left hle] at hproj
            right; exact ⟨congrArg Prod.snd hproj, congrArg Prod.fst hproj⟩
        have h_in_pair : ∀ u x, u ∈ Icc 1 h → x ∈ Reps → rep u = x → u = x ∨ u = φ x := by
          intro u x hu _ hru
          rcases h_rep_eq_cases u hu with h | h
          · left; rw [← hru, h]
          · right; rw [← hru, h, hφ_invol u hu]
        rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · have hu := h_in_pair ij.1 xy.1 hi (Finset.mem_filter.mpr hx) r1
          have hv := h_in_pair ij.2 xy.2 hj (Finset.mem_filter.mpr hy) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · left; exact Prod.ext hu hv
          · right; left; exact Prod.ext hu hv
          · right; right; right; left; exact Prod.ext hu hv
          · right; right; right; right; left; exact Prod.ext hu hv
        · have hu := h_in_pair ij.1 xy.2 hi (Finset.mem_filter.mpr hy) r1
          have hv := h_in_pair ij.2 xy.1 hj (Finset.mem_filter.mpr hx) r2
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; left; exact Prod.ext hu hv
          · exfalso; rw [hu, hv] at hij_lt; omega
          · right; right; right; right; right; exact Prod.ext hu hv
      · rintro ⟨hij, hcases⟩
        refine ⟨hij, ?_⟩
        have hrx : rep xy.1 = xy.1 := by dsimp only [rep]; rw [if_pos hx_lt]
        have hry : rep xy.2 = xy.2 := by dsimp only [rep]; rw [if_pos hy_lt]
        have hrφx : rep (φ xy.1) = xy.1 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.1 hx_mem]; omega), hφ_invol xy.1 hx_mem]
        have hrφy : rep (φ xy.2) = xy.2 := by
          dsimp only [rep]; rw [if_neg (by rw [hφ_invol xy.2 hy_mem]; omega), hφ_invol xy.2 hy_mem]
        dsimp only [proj]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hrx, hry, hrφx, hrφy]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
        · rw [min_eq_right (le_of_lt hxy_lt), max_eq_left (le_of_lt hxy_lt)]
    have h_mem_invs : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
        ((u, v) ∈ invs ↔ u < v ∧ f v < f u) := by
      intro u v hu hv
      simp only [invs, Finset.mem_filter, mem_orderedPairs]
      tauto
    by_cases hfeq : f xy.1 = f xy.2
    · rw [if_neg (by tauto)]
      have hset : invs.filter (fun ij => proj ij = xy) = ∅ := by
        ext ij
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        rw [h_elem ij] at hmem
        rcases hmem with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
        · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
        · rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
        · rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
        · rw [h_mem_invs _ _ hφx_mem hy_mem, hfx] at hij; omega
        · rw [h_mem_invs _ _ hφx_mem hφy_mem, hfx, hfy] at hij; omega
        · rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
      rw [hset, Finset.card_empty]
    · have hne_f : f xy.1 ≠ f xy.2 := hfeq
      rcases lt_or_gt_of_ne hne_f with hf_lt | hf_gt
      · -- f xy.1 < f xy.2: inversions come from (v, u) ∈ {y, φ y} × {x, φ x} with v < u
        by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
        · rw [if_pos ⟨hne_f, hcross⟩]
          have hset : invs.filter (fun ij => proj ij = xy) = {(xy.2, φ xy.1)} := by
            ext ij; rw [h_elem ij]; simp only [Finset.mem_singleton]
            constructor
            · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
              · rfl
              · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
            · rintro rfl
              exact ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨hcross.1, by rw [hfx]; exact hf_lt⟩,
                Or.inr (Or.inr (Or.inl rfl))⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg (by tauto)]
          by_cases hnest : φ xy.2 < φ xy.1
          · have hset : invs.filter (fun ij => proj ij = xy) =
                {(xy.2, φ xy.1), (φ xy.2, φ xy.1)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · exfalso; rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
                · left; rfl
                · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
                · right; rfl
              · rintro (rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hy_mem hφx_mem).mpr ⟨by omega, by rw [hfx]; exact hf_lt⟩,
                    Or.inr (Or.inr (Or.inl rfl))⟩
                · exact ⟨(h_mem_invs _ _ hφy_mem hφx_mem).mpr ⟨hnest, by rw [hfx, hfy]; exact hf_lt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
            rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
          · have hdisj : φ xy.1 < xy.2 := by
              have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
              omega
            have hset : invs.filter (fun ij => proj ij = xy) = ∅ := by
              ext ij; simp only [Finset.notMem_empty, iff_false]; intro hmem; rw [h_elem ij] at hmem
              rcases hmem with ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · rw [h_mem_invs _ _ hx_mem hy_mem] at hij; omega
              · rw [h_mem_invs _ _ hx_mem hφy_mem, hfy] at hij; omega
              · rw [h_mem_invs _ _ hy_mem hφx_mem] at hij; omega
              · rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
              · rw [h_mem_invs _ _ hφy_mem hφx_mem] at hij; omega
            rw [hset, Finset.card_empty]
      · -- f xy.2 < f xy.1: inversions come from (u, v) ∈ {x, φ x} × {y, φ y} with u < v
        by_cases hcross : xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2
        · rw [if_pos ⟨hne_f, hcross⟩]
          have hset : invs.filter (fun ij => proj ij = xy) =
              {(xy.1, xy.2), (xy.1, φ xy.2), (φ xy.1, φ xy.2)} := by
            ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
              · left; rfl
              · right; left; rfl
              · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
              · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
              · right; right; rfl
              · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
            · rintro (rfl | rfl | rfl)
              · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
              · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨(h_mem_invs _ _ hφx_mem hφy_mem).mpr ⟨hcross.2, by rw [hfx, hfy]; exact hf_gt⟩,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          rw [hset]
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
          rw [Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
        · rw [if_neg (by tauto)]
          by_cases hnest : φ xy.2 < φ xy.1
          · have hset : invs.filter (fun ij => proj ij = xy) = {(xy.1, xy.2), (xy.1, φ xy.2)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · left; rfl
                · right; rfl
                · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφx_mem hφy_mem] at hij; omega
                · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
              · rintro (rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
                · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                    Or.inr (Or.inl rfl)⟩
            rw [hset, Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
          · have hdisj : φ xy.1 < xy.2 := by
              have hφ_gt : φ xy.1 < φ xy.2 := lt_of_le_of_ne (le_of_not_gt hnest) hφ_ne_xy
              omega
            have hset : invs.filter (fun ij => proj ij = xy) =
                {(xy.1, xy.2), (xy.1, φ xy.2), (φ xy.1, xy.2), (φ xy.1, φ xy.2)} := by
              ext ij; rw [h_elem ij]; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hij, rfl | rfl | rfl | rfl | rfl | rfl⟩
                · left; rfl
                · right; left; rfl
                · exfalso; rw [h_mem_invs _ _ hy_mem hφx_mem, hfx] at hij; omega
                · right; right; left; rfl
                · right; right; right; rfl
                · exfalso; rw [h_mem_invs _ _ hφy_mem hφx_mem, hfx, hfy] at hij; omega
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨(h_mem_invs _ _ hx_mem hy_mem).mpr ⟨hxy_lt, hf_gt⟩, Or.inl rfl⟩
                · exact ⟨(h_mem_invs _ _ hx_mem hφy_mem).mpr ⟨by omega, by rw [hfy]; exact hf_gt⟩,
                    Or.inr (Or.inl rfl)⟩
                · exact ⟨(h_mem_invs _ _ hφx_mem hy_mem).mpr ⟨hdisj, by rw [hfx]; exact hf_gt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
                · exact ⟨(h_mem_invs _ _ hφx_mem hφy_mem).mpr ⟨by omega, by rw [hfx, hfy]; exact hf_gt⟩,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
            rw [hset]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
            rw [Finset.card_pair (by intro he; have := congrArg Prod.fst he; have := congrArg Prod.snd he; omega)]
  rw [invCount_eq_filter_orderedPairs]
  change invs.card % 2 = _
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Rpairs) (fun ij hij => h_proj_mem ij hij)]
  rw [Finset.sum_nat_mod]
  have hsum : (∑ xy ∈ Rpairs, (invs.filter (fun ij => proj ij = xy)).card % 2) =
      ∑ xy ∈ Rpairs, (if f xy.1 ≠ f xy.2 ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2 then 1 else 0) :=
    Finset.sum_congr rfl h_fiber_mod
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]

theorem case_mod8_eq_5 {p : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 5) :
    r p % 2 = (p - 5) / 8 % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp1 : p % 4 = 1 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  obtain ⟨a, ha1, ha2, ha_sq, ha_cop⟩ := exists_nat_sq_eq_neg_one hp_prime hp1
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set φ : ℕ → ℕ := fun i => R (a * i) p
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := ha_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]; exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with h | h <;> rw [h]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hp2 : p ≠ 2 := by omega
    rcases hz with h1 | h1
    · have ha1' : (a : ZMod p) = 1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
    · have ha1' : (a : ZMod p) = -1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
  have hf_inv : ∀ i ∈ Icc 1 h, R (φ i ^ 4) p = R (i ^ 4) p := by
    intro i _
    dsimp only [φ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    left; push_cast; rw [mul_pow, show (a : ZMod p) ^ 4 = ((a : ZMod p) ^ 2) ^ 2 by ring, ha_sq]
    ring
  have hf_ne : ∀ xy ∈ Rpairs, R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p := by
    intro xy hxy heq
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hxy_lt⟩
    rw [Finset.mem_filter] at hx hy
    rw [R_eq_iff_zmod hp0 hp_odd] at heq
    have hy0 : (xy.2 : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hy.1).1; have := (mem_Icc.mp hy.1).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    rcases heq with h4 | h4
    · have hdiff : ((xy.1 : ZMod p) ^ 2 - (xy.2 : ZMod p) ^ 2) *
          ((xy.1 : ZMod p) ^ 2 - (a : ZMod p) ^ 2 * (xy.2 : ZMod p) ^ 2) = 0 := by
        push_cast at h4; rw [ha_sq]; linear_combination h4
      rcases mul_eq_zero.mp hdiff with hsq1 | hsq2
      · have h12 : ((xy.1 : ZMod p) - xy.2) * ((xy.1 : ZMod p) + xy.2) = 0 := by linear_combination hsq1
        rcases mul_eq_zero.mp h12 with hs | ha'
        · have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hy.1).1 (by have := (mem_Icc.mp hy.1).2; omega) hp_odd (Or.inl (sub_eq_zero.mp hs))
          omega
        · have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hy.1).1 (by have := (mem_Icc.mp hy.1).2; omega) hp_odd (Or.inr (eq_neg_of_add_eq_zero_left ha'))
          omega
      · have h12 : ((xy.1 : ZMod p) - a * xy.2) * ((xy.1 : ZMod p) + a * xy.2) = 0 := by linear_combination hsq2
        rcases mul_eq_zero.mp h12 with hs | ha'
        · have hz : (xy.1 : ZMod p) = (R (a * xy.2) p : ZMod p) ∨
              (xy.1 : ZMod p) = -(R (a * xy.2) p : ZMod p) := by
            rcases R_zmod_eq (k := a * xy.2) hp0 with hr | hr <;> rw [hr]
            · left; push_cast; exact sub_eq_zero.mp hs
            · right; push_cast; linear_combination hs
          have hφy_mem := hφ_mem xy.2 hy.1
          have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hφy_mem).1 (by have := (mem_Icc.mp hφy_mem).2; omega) hp_odd hz
          change xy.1 = φ xy.2 at heq'
          have hφx : φ xy.1 = xy.2 := by rw [heq', hφ_invol xy.2 hy.1]
          omega
        · have hz : (xy.1 : ZMod p) = (R (a * xy.2) p : ZMod p) ∨
              (xy.1 : ZMod p) = -(R (a * xy.2) p : ZMod p) := by
            rcases R_zmod_eq (k := a * xy.2) hp0 with hr | hr <;> rw [hr]
            · right; push_cast; exact eq_neg_of_add_eq_zero_left ha'
            · left; push_cast; linear_combination ha'
          have hφy_mem := hφ_mem xy.2 hy.1
          have heq' := Icc_zmod_eq_or_neg_eq (mem_Icc.mp hx.1).1 (by have := (mem_Icc.mp hx.1).2; omega)
            (mem_Icc.mp hφy_mem).1 (by have := (mem_Icc.mp hφy_mem).2; omega) hp_odd hz
          change xy.1 = φ xy.2 at heq'
          have hφx : φ xy.1 = xy.2 := by rw [heq', hφ_invol xy.2 hy.1]
          omega
    · -- (xy.1 : ZMod p)^4 = -(xy.2 : ZMod p)^4 contradicts p % 8 = 5!
      let z : (ZMod p)ˣ := Units.mk0 ((xy.1 : ZMod p) / xy.2) (by
        apply div_ne_zero _ hy0
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx.1).1; have := (mem_Icc.mp hx.1).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega))
      have hz4 : (z : ZMod p) ^ 4 = -1 := by
        change ((xy.1 : ZMod p) / xy.2) ^ 4 = -1
        push_cast at h4 ⊢
        field_simp
        rw [h4]
      have hz8 : z ^ 8 = 1 := by
        ext; push_cast; rw [show (z : ZMod p) ^ 8 = ((z : ZMod p) ^ 4) ^ 2 by ring, hz4]; ring
      have hz4_ne : z ^ 4 ≠ 1 := by
        intro h1
        have hval : (-1 : ZMod p) = 1 := by rw [← hz4, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -hval
        rw [ZMod.natCast_eq_zero_iff] at h20
        have hp2 : p ≠ 2 := by omega
        exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h20) hp_prime.two_le)
      have hord : orderOf z = 8 := by
        have hdvd : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
        have hndvd : ¬ orderOf z ∣ 4 := fun hd => hz4_ne (orderOf_dvd_iff_pow_eq_one.mp hd)
        have hpos : 0 < orderOf z := orderOf_pos z
        have hle : orderOf z ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
        interval_cases hord_v : orderOf z <;> simp_all
      have hdvd_card : orderOf z ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rw [ZMod.card_units, hord] at hdvd_card
      omega
  have h1 := invCount_eq_mod_two_of_phi_inv h φ (fun i => R (i ^ 4) p) hφ_mem hφ_invol hφ_ne hf_inv
  have hfilter_eq :
      Rpairs.filter (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) =
        Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2) := by
    ext xy
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxy, _, hc⟩; exact ⟨hxy, hc⟩
    · rintro ⟨hxy, hc⟩; exact ⟨hxy, hf_ne xy hxy, hc⟩
  have hc := crossings_mod_two hp_prime hp1 ha_cop ha_sq
  dsimp only at hc
  have hCross_def : ({xy ∈ Rpairs | xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
      ({xy ∈ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} ×ˢ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} |
        xy.1 < xy.2 ∧ xy.2 < R (a * xy.1) p ∧ R (a * xy.1) p < R (a * xy.2) p}) := by
    ext xy; simp only [Rpairs, Reps, Finset.mem_filter]; dsimp only [h, φ]; tauto
  rw [r_eq_invCount, h1, hfilter_eq, hCross_def, hc]
  have hm_eq_nat : (p - 1) / 4 = m := rfl
  rw [hm_eq_nat]
  have hm_odd : m = 2 * ((p - 5) / 8) + 1 := by omega
  have hm_prod : m * (m - 1) / 2 = (2 * ((p - 5) / 8) + 1) * ((p - 5) / 8) := by
    rw [hm_odd]
    have : 2 * ((p - 5) / 8) + 1 - 1 = 2 * ((p - 5) / 8) := by omega
    rw [this]
    have : (2 * ((p - 5) / 8) + 1) * (2 * ((p - 5) / 8)) =
        2 * ((2 * ((p - 5) / 8) + 1) * ((p - 5) / 8)) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hm_prod, Nat.mul_mod, show (2 * ((p - 5) / 8) + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]

/-! ## Case p ≡ 1 (mod 8) -/

private lemma prod_one_sub_zeta_pow {p : ℕ} (hp_prime : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    ∏ j ∈ Ico 1 p, (1 - ζ ^ j) = (p : ℂ) := by
  have hp0 : 0 < p := hp_prime.pos
  have : NeZero p := ⟨by omega⟩
  have hroots : Polynomial.nthRootsFinset p (1 : ℂ) = (Finset.range p).image (fun j => ζ ^ j) := by
    symm
    apply eq_of_subset_of_card_le
    · intro ξ hξ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hξ
      rw [Polynomial.mem_nthRootsFinset hp0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn]
      · rw [Finset.card_range, Polynomial.nthRootsFinset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p (1 : ℂ))
      · intro i hi j hj hij
        rw [Finset.coe_range, Set.mem_Iio] at hi hj
        exact hζ.pow_inj hi hj hij
  have hpoly : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      ∏ j ∈ Finset.range p, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hp0 hζ, hroots, Finset.prod_image]
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hζ.pow_inj hi hj hij
  have hrange : Finset.range p = insert 0 (Ico 1 p) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : 0 ∉ Ico 1 p := by simp
  rw [hrange, Finset.prod_insert h0_not_mem, pow_zero, map_one] at hpoly
  have hgeom : (Polynomial.X : Polynomial ℂ) ^ p - 1 =
      (Polynomial.X - 1) * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom] at hpoly
  have hcancel : (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℂ) ^ i) =
      ∏ j ∈ Ico 1 p, (Polynomial.X - Polynomial.C (ζ ^ j)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) hpoly
  have heval := congrArg (Polynomial.eval 1) hcancel
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C] at heval
  exact heval.symm

private noncomputable def zpowZMod {p : ℕ} (ζ : ℂ) (u : ZMod p) : ℂ := ζ ^ u.val

private lemma zpowZMod_zero {p : ℕ} {ζ : ℂ} : zpowZMod (p := p) ζ 0 = 1 := by
  simp [zpowZMod, ZMod.val_zero]

private lemma zpowZMod_natCast {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (n : ℕ) :
    zpowZMod (p := p) ζ (n : ZMod p) = ζ ^ n := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [zpowZMod]
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zpowZMod_add {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (u v : ZMod p) :
    zpowZMod (p := p) ζ (u + v) = zpowZMod ζ u * zpowZMod ζ v := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [zpowZMod]
  rw [ZMod.val_add]
  have hmod : ζ ^ ((u.val + v.val) % p) = ζ ^ (u.val + v.val) := by
    have h1 : u.val + v.val = p * ((u.val + v.val) / p) + (u.val + v.val) % p :=
      (Nat.div_add_mod (u.val + v.val) p).symm
    conv_rhs => rw [h1, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hmod, pow_add]

private lemma zpowZMod_neg {p : ℕ} {ζ : ℂ} (hp0 : 0 < p) (hζ : ζ ^ p = 1) (u : ZMod p) :
    zpowZMod (p := p) ζ (-u) = (zpowZMod ζ u)⁻¹ := by
  have hne : zpowZMod (p := p) ζ u ≠ 0 := by
    dsimp only [zpowZMod]
    apply pow_ne_zero
    intro h0
    rw [h0, zero_pow (by omega)] at hζ
    exact zero_ne_one hζ
  apply eq_inv_of_mul_eq_one_left
  rw [← zpowZMod_add hp0 hζ, neg_add_cancel, zpowZMod_zero]

private lemma two_cos_eq_zpowZMod {p : ℕ} (hp0 : 0 < p) (k : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
    2 * (Real.cos (2 * Real.pi * (k : ℝ) / p) : ℂ) =
      zpowZMod (p := p) ζ (k : ZMod p) + zpowZMod (p := p) ζ (-(k : ZMod p)) := by
  dsimp only
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ζ ^ p = 1 := (Complex.isPrimitiveRoot_exp p (by omega)).pow_eq_one
  rw [zpowZMod_neg hp0 hζ, zpowZMod_natCast hp0 hζ]
  have hcos : (Real.cos (2 * Real.pi * (k : ℝ) / p) : ℂ) =
      (Complex.exp ((2 * Real.pi * (k : ℝ) / p : ℝ) * Complex.I) +
       Complex.exp (-((2 * Real.pi * (k : ℝ) / p : ℝ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring_nf
  rw [hcos]
  have hexp : Complex.exp (((2 * Real.pi * (k : ℝ) / p : ℝ) : ℂ) * Complex.I) = ζ ^ k := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_neg, hexp]
  ring

private lemma two_cos_sub_two_cos {p : ℕ} (hp0 : 0 < p) (u v : ZMod p) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
    let e := zpowZMod (p := p) ζ
    (e u + e (-u)) - (e v + e (-v)) = -e (-v) * (e (v - u) - 1) * (e (v + u) - 1) := by
  dsimp only
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ζ ^ p = 1 := (Complex.isPrimitiveRoot_exp p (by omega)).pow_eq_one
  set e := zpowZMod (p := p) ζ
  have h1 : e (-v) * e (v + u) = e u := by
    dsimp only [e]; rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h2 : e (-v) * e (v - u) = e (-u) := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h3 : e (v - u) * e (v + u) = e (v + v) := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  have h4 : e (-v) * e (v + v) = e v := by
    rw [← zpowZMod_add hp0 hζ]; congr 1; ring
  calc (e u + e (-u)) - (e v + e (-v))
      = -(e v) + e u + e (-u) - e (-v) := by ring
    _ = -(e (-v) * e (v + v)) + e (-v) * e (v + u) + e (-v) * e (v - u) - e (-v) := by
        rw [h1, h2, h4]
    _ = -(e (-v) * (e (v - u) * e (v + u))) + e (-v) * e (v + u) + e (-v) * e (v - u) - e (-v) := by
        rw [h3]
    _ = -e (-v) * (e (v - u) - 1) * (e (v + u) - 1) := by ring

private lemma neg_one_pow_mul_neg_iff {n : ℕ} {B : ℝ} (hB : 0 < B) :
    (-1 : ℝ) ^ n * B < 0 ↔ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [neg_one_pow_eq_pow_mod_two, h, pow_zero, one_mul]
    constructor
    · intro hlt; exact absurd hlt (not_lt.mpr (le_of_lt hB))
    · intro h1; exact absurd h1 (by omega)
  · rw [neg_one_pow_eq_pow_mod_two, h, pow_one]
    exact ⟨fun _ => rfl, fun _ => mul_neg_of_neg_of_pos (by norm_num) hB⟩

private lemma mod8_zmod_legendre {p b : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (QuadReps : Finset ℕ) (hQuad_card : QuadReps.card = (p - 1) / 8)
    (hr₀_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R ((xr.1 : ZMod p) * (b : ZMod p) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr₁_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R (((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val)).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr₂_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R (((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val)).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set (ℕ × Fin 4)) (Icc 1 ((p - 1) / 2)))
    (hr_parity : r p % 2 = ((p - 1) / 8 +
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card)) % 2) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by intro h9; rw [h9] at hp_prime; norm_num at hp_prime
    omega
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set k := (p - 1) / 8
  let b₀ : ZMod p := (b : ZMod p)
  have hb0_ne0 : b₀ ≠ 0 := by
    intro h0; dsimp only [b₀] at h0; rw [h0, zero_pow (by norm_num)] at hb0_4
    exact one_ne_zero (neg_eq_zero.mp hb0_4.symm)
  let a₀ : ZMod p := b₀ ^ 2
  have ha0_sq : a₀ ^ 2 = -1 := by dsimp only [a₀, b₀]; rw [← pow_mul]; exact hb0_4
  have hb0_pows_ne : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → b₀ ^ r ≠ 1 ∧ b₀ ^ r ≠ -1 := by
    intro r hr1 hr3
    have hsq_ne : a₀ ≠ 1 ∧ a₀ ≠ -1 := by
      constructor <;> intro h1
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
    interval_cases r
    · constructor <;> intro h1
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, one_pow]
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, neg_one_sq]
    · exact hsq_ne
    · constructor <;> intro h1
      · have h3 : b₀ = -1 := by
          calc b₀ = b₀ * 1 := (mul_one _).symm
            _ = b₀ * b₀ ^ 3 := by rw [h1]
            _ = b₀ ^ 4 := by ring
            _ = -1 := hb0_4
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, neg_one_sq]
      · have h3 : b₀ = 1 := by
          calc b₀ = -b₀ * (-1) := by ring
            _ = -b₀ * b₀ ^ 3 := by rw [h1]
            _ = -(b₀ ^ 4) := by ring
            _ = -(-1) := by rw [hb0_4]
            _ = 1 := by ring
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, one_pow]
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ (Finset.univ : Finset (Fin 4))
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let N₁ : ℕ := (s₁.filter (fun xr => h < (f₁ xr).val)).card
  let N₂ : ℕ := (s₁.filter (fun xr => h < (f₂ xr).val)).card
  -- Half-factorial in ZMod p
  let H : ZMod p := ∏ r ∈ Icc 1 h, (r : ZMod p)
  have hH_sq : H ^ 2 = -1 := by
    have hwil := ZMod.wilsons_lemma p
    have hfact_eq : ((p - 1).factorial : ZMod p) = ∏ j ∈ Icc 1 (p - 1), (j : ZMod p) := by
      have h_ico : (p - 1).factorial = ∏ j ∈ Icc 1 (p - 1), j := by
        clear hwil
        induction p - 1 with
        | zero => simp
        | succ n ih =>
          rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]
      rw [h_ico, Nat.cast_prod]
    have hsplit_p : Icc 1 (p - 1) = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_p : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega)
    have htop_prod : (∏ j ∈ Icc (h + 1) (p - 1), (j : ZMod p)) = (-1 : ZMod p) ^ h * H := by
      have hbij : (∏ j ∈ Icc (h + 1) (p - 1), (j : ZMod p)) =
          ∏ r ∈ Icc 1 h, (-(r : ZMod p)) := by
        refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨p - r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          have : (p - j : ℕ) + j = p := by omega
          have hz : (j : ZMod p) + ((p - j : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, add_comm, this, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left hz
      rw [hbij]
      have h_mul : (∏ r ∈ Icc 1 h, (-(r : ZMod p))) = ∏ r ∈ Icc 1 h, ((-1 : ZMod p) * (r : ZMod p)) := by
        apply Finset.prod_congr rfl; intro r _; ring
      rw [h_mul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, show h + 1 - 1 = h by omega]
    rw [hfact_eq, hsplit_p, Finset.prod_union hdisj_p, htop_prod] at hwil
    have hh_even : (-1 : ZMod p) ^ h = 1 := by
      rw [show h = 2 * m by omega, pow_mul]; ring
    rw [hh_even, one_mul, ← sq] at hwil
    change H ^ 2 = -1 at hwil
    exact hwil
  have hR_zmod_side : ∀ (u : ZMod p) (r : ℕ), r ∈ Icc 1 h → R u.val p = r →
      (¬ h < u.val → u = (r : ZMod p)) ∧ (h < u.val → u = -(r : ZMod p)) := by
    intro u r hr hRu
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have hu_lt : u.val < p := ZMod.val_lt u
    have hu_ne0 : u.val ≠ 0 := by
      intro h0; rw [h0] at hRu; dsimp only [R] at hRu; simp at hRu; omega
    constructor
    · intro hle
      rw [R_eq_self (by omega) hp_odd] at hRu
      rw [← hRu, ZMod.natCast_zmod_val]
    · intro hgt
      have hRu' : R u.val p = p - u.val := by
        dsimp only [R]; rw [Nat.mod_eq_of_lt hu_lt, min_eq_right (by omega)]
      rw [hRu'] at hRu
      have hsum : u.val + r = p := by omega
      have hsum_z : u + (r : ZMod p) = 0 := by
        calc u + (r : ZMod p) = (u.val : ZMod p) + (r : ZMod p) := by rw [ZMod.natCast_zmod_val]
          _ = ((u.val + r : ℕ) : ZMod p) := by push_cast; ring
          _ = (p : ZMod p) := by rw [hsum]
          _ = 0 := ZMod.natCast_self p
      exact eq_neg_of_add_eq_zero_left hsum_z
  have h_prod_bij_sign : ∀ (g : ℕ × Fin 4 → ZMod p)
      (hg_bij : Set.BijOn (fun xr => R (g xr).val p) (s₁ : Set (ℕ × Fin 4)) (Icc 1 h)),
      (∏ xr ∈ s₁, g xr) = (-1 : ZMod p) ^ (s₁.filter (fun xr => h < (g xr).val)).card * H := by
    intro g hg_bij
    have hcongr : (∏ xr ∈ s₁, g xr) =
        ∏ xr ∈ s₁, ((if h < (g xr).val then (-1 : ZMod p) else 1) * (R (g xr).val p : ZMod p)) := by
      apply Finset.prod_congr rfl
      intro xr hxr
      have hr := hg_bij.mapsTo hxr
      have hs := hR_zmod_side (g xr) (R (g xr).val p) hr rfl
      by_cases hgt : h < (g xr).val
      · rw [if_pos hgt, neg_one_mul]; exact hs.2 hgt
      · rw [if_neg hgt, one_mul]; exact hs.1 hgt
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not s₁ (fun xr => h < (g xr).val)]
      have h1 : (∏ xr ∈ s₁.filter (fun xr => h < (g xr).val),
          if h < (g xr).val then (-1 : ZMod p) else 1) =
          (-1 : ZMod p) ^ (s₁.filter (fun xr => h < (g xr).val)).card := by
        rw [← Finset.prod_const (b := (-1 : ZMod p))]
        apply Finset.prod_congr rfl; intro xr hxr; rw [if_pos (Finset.mem_filter.mp hxr).2]
      have h2 : (∏ xr ∈ s₁.filter (fun xr => ¬ h < (g xr).val),
          if h < (g xr).val then (-1 : ZMod p) else 1) = 1 :=
        Finset.prod_eq_one (fun xr hxr => if_neg (Finset.mem_filter.mp hxr).2)
      rw [h1, h2, mul_one]
    · refine Finset.prod_bij (fun xr _ => R (g xr).val p)
        (fun xr hxr => hg_bij.mapsTo hxr)
        (fun xr1 h1 xr2 h2 heq => hg_bij.injOn h1 h2 heq)
        (fun r hr => by obtain ⟨xr, hxr, hfxr⟩ := hg_bij.surjOn hr; exact ⟨xr, hxr, hfxr⟩)
        (fun _ _ => rfl)
  have hf1_prod_zmod : (∏ xr ∈ s₁, f₁ xr) = (-1 : ZMod p) ^ N₁ * H :=
    h_prod_bij_sign f₁ hr₁_bij
  have hf2_prod_zmod : (∏ xr ∈ s₁, f₂ xr) = (-1 : ZMod p) ^ N₂ * H :=
    h_prod_bij_sign f₂ hr₂_bij
  let P_x : ZMod p := ∏ x ∈ QuadReps, (x : ZMod p)
  have hPx_8 : P_x ^ 8 = -(-1 : ZMod p) ^ k := by
    let f₀ : ℕ × Fin 4 → ℕ := fun xr => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p
    have hH2_bij : H ^ 2 = ∏ xr ∈ s₁, (f₀ xr : ZMod p) ^ 2 := by
      have h1 : H ^ 2 = ∏ r ∈ Icc 1 h, (r : ZMod p) ^ 2 := by
        dsimp only [H]; rw [sq, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro r _; ring
      rw [h1]
      symm
      refine Finset.prod_bij (fun xr _ => f₀ xr) (fun xr hxr => hr₀_bij.mapsTo hxr)
        (fun xr1 h1 xr2 h2 heq => hr₀_bij.injOn h1 h2 heq)
        (fun r hr => by obtain ⟨xr, hxr, hfxr⟩ := hr₀_bij.surjOn hr; exact ⟨xr, hxr, hfxr⟩)
        (fun _ _ => rfl)
    have hsq_eq : (∏ xr ∈ s₁, (f₀ xr : ZMod p) ^ 2) =
        ∏ xr ∈ s₁, ((xr.1 : ZMod p) * b₀ ^ xr.2.val) ^ 2 := by
      apply Finset.prod_congr rfl
      intro xr _
      have hR := R_zmod_eq (k := ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val) hp0
      simp only [ZMod.natCast_zmod_val] at hR
      rcases hR with h | h <;> dsimp only [f₀] <;> rw [h]
      ring
    rw [hH_sq, hsq_eq] at hH2_bij
    have hcalc : (∏ xr ∈ s₁, ((xr.1 : ZMod p) * b₀ ^ xr.2.val) ^ 2) =
        P_x ^ 8 * (-1 : ZMod p) ^ k := by
      dsimp only [s₁]
      rw [Finset.prod_product]
      have h_inner : ∀ x : ℕ, (∏ r : Fin 4, ((x : ZMod p) * b₀ ^ r.val) ^ 2) =
          (x : ZMod p) ^ 8 * (-1 : ZMod p) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * b₀ ^ 0) ^ 2 * ((x : ZMod p) * b₀ ^ 1) ^ 2 *
              ((x : ZMod p) * b₀ ^ 2) ^ 2 * ((x : ZMod p) * b₀ ^ 3) ^ 2
            = (x : ZMod p) ^ 8 * (b₀ ^ 4) ^ 3 := by ring
          _ = (x : ZMod p) ^ 8 * (-1 : ZMod p) ^ 3 := by rw [hb0_4]
          _ = (x : ZMod p) ^ 8 * (-1 : ZMod p) := by ring
      have hc2 : (∏ x ∈ QuadReps, ∏ r : Fin 4, ((x : ZMod p) * b₀ ^ r.val) ^ 2) =
          ∏ x ∈ QuadReps, ((x : ZMod p) ^ 8 * (-1 : ZMod p)) :=
        Finset.prod_congr rfl (fun x _ => h_inner x)
      rw [hc2, Finset.prod_mul_distrib, Finset.prod_const, hQuad_card]
      congr 1
      dsimp only [P_x]
      rw [← Finset.prod_pow]
    rw [hcalc] at hH2_bij
    have hk_eq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow, show (-1 : ZMod p) * (-1 : ZMod p) = 1 by ring, one_pow]
    calc P_x ^ 8 = P_x ^ 8 * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by rw [hk_eq, mul_one]
      _ = (P_x ^ 8 * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
      _ = (-1 : ZMod p) * (-1 : ZMod p) ^ k := by rw [← hH2_bij]
      _ = -(-1 : ZMod p) ^ k := by ring
  have hf12_prod_alg : (∏ xr ∈ s₁, f₁ xr) * (∏ xr ∈ s₁, f₂ xr) = -((a₀ - 1) ^ h) := by
    have hp1_alg : (∏ xr ∈ s₁, f₁ xr) = P_x ^ 4 * (b₀ - 1) ^ h * (-a₀) ^ k := by
      dsimp only [s₁, f₁]
      rw [Finset.prod_product]
      have h_in : ∀ x : ℕ, (∏ r : Fin 4, (x : ZMod p) * (b₀ - 1) * (-b₀) ^ r.val) =
          (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-a₀) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 0) * ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 1) *
              ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 2) * ((x : ZMod p) * (b₀ - 1) * (-b₀) ^ 3)
            = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (b₀ ^ 4 * b₀ ^ 2) := by ring
          _ = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-1 * a₀) := by rw [hb0_4]
          _ = (x : ZMod p) ^ 4 * (b₀ - 1) ^ 4 * (-a₀) := by ring
      rw [Finset.prod_congr rfl (fun x _ => h_in x), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hQuad_card]
      dsimp only [P_x]
      rw [← Finset.prod_pow, ← pow_mul, show 4 * k = h by omega]
    have hp2_alg : (∏ xr ∈ s₁, f₂ xr) = P_x ^ 4 * (b₀ + 1) ^ h * (-a₀) ^ k := by
      dsimp only [s₁, f₂]
      rw [Finset.prod_product]
      have h_in : ∀ x : ℕ, (∏ r : Fin 4, (x : ZMod p) * (b₀ + 1) * b₀ ^ r.val) =
          (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-a₀) := by
        intro x
        rw [Fin.prod_univ_four]
        calc ((x : ZMod p) * (b₀ + 1) * b₀ ^ 0) * ((x : ZMod p) * (b₀ + 1) * b₀ ^ 1) *
              ((x : ZMod p) * (b₀ + 1) * b₀ ^ 2) * ((x : ZMod p) * (b₀ + 1) * b₀ ^ 3)
            = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (b₀ ^ 4 * b₀ ^ 2) := by ring
          _ = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-1 * a₀) := by rw [hb0_4]
          _ = (x : ZMod p) ^ 4 * (b₀ + 1) ^ 4 * (-a₀) := by ring
      rw [Finset.prod_congr rfl (fun x _ => h_in x), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hQuad_card]
      dsimp only [P_x]
      rw [← Finset.prod_pow, ← pow_mul, show 4 * k = h by omega]
    rw [hp1_alg, hp2_alg]
    have ha_k : (-a₀) ^ k * (-a₀) ^ k = (-1 : ZMod p) ^ k := by
      rw [← mul_pow, show (-a₀) * (-a₀) = a₀ ^ 2 by ring, ha0_sq]
    have hk_sq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow, show (-1 : ZMod p) * (-1 : ZMod p) = 1 by ring, one_pow]
    calc (P_x ^ 4 * (b₀ - 1) ^ h * (-a₀) ^ k) * (P_x ^ 4 * (b₀ + 1) ^ h * (-a₀) ^ k)
        = P_x ^ 8 * ((b₀ - 1) * (b₀ + 1)) ^ h * ((-a₀) ^ k * (-a₀) ^ k) := by rw [mul_pow]; ring
      _ = (-(-1 : ZMod p) ^ k) * (b₀ ^ 2 - 1) ^ h * (-1 : ZMod p) ^ k := by
          rw [hPx_8, ha_k]; congr 2; ring
      _ = -(b₀ ^ 2 - 1) ^ h * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by ring
      _ = -((a₀ - 1) ^ h) := by rw [hk_sq, mul_one]
  have hN_pow_eq : (-1 : ZMod p) ^ (N₁ + N₂) = (a₀ - 1) ^ h := by
    have hprod_eq : (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H) = -((a₀ - 1) ^ h) := by
      rw [← hf1_prod_zmod, ← hf2_prod_zmod, hf12_prod_alg]
    have h_lhs : (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H) = -((-1 : ZMod p) ^ (N₁ + N₂)) := by
      calc (-1 : ZMod p) ^ N₁ * H * ((-1 : ZMod p) ^ N₂ * H)
          = ((-1 : ZMod p) ^ N₁ * (-1 : ZMod p) ^ N₂) * H ^ 2 := by ring
        _ = (-1 : ZMod p) ^ (N₁ + N₂) * (-1) := by rw [← pow_add, hH_sq]
        _ = -((-1 : ZMod p) ^ (N₁ + N₂)) := by ring
    rw [h_lhs] at hprod_eq
    exact neg_inj.mp hprod_eq
  have hp_div2 : p / 2 = h := by omega
  have h_leg_neg1 : legendreSym p (-1) = 1 := by
    have hsq_neg1 : IsSquare (-1 : ZMod p) := ⟨a₀, by rw [← sq]; exact ha0_sq.symm⟩
    have hne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have : (1 : ZMod p) = 0 := by simp at h0
      exact one_ne_zero this
    exact (legendreSym.eq_one_iff p hne0).mpr (by simpa using hsq_neg1)
  have h_leg_two : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hp8]
    decide
  let c₀ : ZMod p := b₀ + b₀⁻¹
  have hc0_sq : c₀ ^ 2 = 2 := by
    have hb2_inv : (b₀ ^ 2)⁻¹ = -(b₀ ^ 2) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      calc -(b₀ ^ 2) * b₀ ^ 2 = -(b₀ ^ 4) := by ring
        _ = -(-1) := by rw [hb0_4]
        _ = 1 := by ring
    calc c₀ ^ 2 = (b₀ + b₀⁻¹) ^ 2 := rfl
      _ = b₀ ^ 2 + 2 * (b₀ * b₀⁻¹) + (b₀ ^ 2)⁻¹ := by ring
      _ = b₀ ^ 2 + 2 * 1 + -(b₀ ^ 2) := by rw [mul_inv_cancel₀ hb0_ne0, hb2_inv]
      _ = 2 := by ring
  have hc0_ne0 : c₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hc0_sq
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; exact hc0_sq.symm
    rw [ZMod.natCast_eq_zero_iff] at h20
    have := Nat.le_of_dvd (by norm_num) h20
    omega
  have ha0_plus_sq : (a₀ + 1) ^ 2 = (b₀ * c₀) ^ 2 := by
    calc (a₀ + 1) ^ 2 = (b₀ ^ 2 + 1) ^ 2 := rfl
      _ = b₀ ^ 4 + 2 * b₀ ^ 2 + 1 := by ring
      _ = -1 + 2 * b₀ ^ 2 + 1 := by rw [hb0_4]
      _ = b₀ ^ 2 * 2 := by ring
      _ = b₀ ^ 2 * c₀ ^ 2 := by rw [hc0_sq]
      _ = (b₀ * c₀) ^ 2 := by ring
  have h_leg_a0_sub : legendreSym p ((a₀ - 1).val : ℤ) = legendreSym p ((a₀ + 1).val : ℤ) := by
    have hmul : (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ) : ZMod p) = (-2 : ℤ) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      calc (a₀ - 1) * (a₀ + 1) = a₀ ^ 2 - 1 := by ring
        _ = -1 - 1 := by rw [ha0_sq]
        _ = (-2 : ZMod p) := by push_cast; ring
    have hneg2 : legendreSym p (-2) = 1 := by
      rw [show (-2 : ℤ) = (-1) * 2 by ring, legendreSym.mul, h_leg_neg1, h_leg_two]; ring
    have hleg_mul : legendreSym p (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) = 1 := by
      have h1 := legendreSym.eq_pow p (((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ))
      have h2 := legendreSym.eq_pow p (-2)
      rw [Int.cast_mul, hmul, ← h2, hneg2] at h1
      have h_ne : (-1 : ZMod p) ≠ 1 ∧ (-1 : ZMod p) ≠ 0 ∧ (1 : ZMod p) ≠ 0 := by
        refine ⟨?_, ?_, one_ne_zero⟩
        · intro h1'; have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -h1'
          rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
        · intro h0; exact one_ne_zero (neg_eq_zero.mp h0)
      by_cases hz : (((((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) : ZMod p) = 0)
      · rw [(legendreSym.eq_zero_iff p _).mpr (by simpa only [Int.cast_mul] using hz)] at h1
        simp at h1
      · by_cases hsq : IsSquare (((((a₀ - 1).val : ℤ) * ((a₀ + 1).val : ℤ)) : ZMod p))
        · exact (legendreSym.eq_one_iff p (by simpa only [Int.cast_mul] using hz)).mpr
            (by simpa only [Int.cast_mul] using hsq)
        · rw [(legendreSym.eq_neg_one_iff p).mpr (by simpa only [Int.cast_mul] using hsq)] at h1
          simp at h1; exact absurd h1 h_ne.1
    rw [legendreSym.mul] at hleg_mul
    by_cases h1 : legendreSym p ((a₀ - 1).val : ℤ) = 1
    · rw [h1, one_mul] at hleg_mul; rw [h1, hleg_mul]
    · have ha_sub_ne0 : ((a₀ - 1 : ZMod p) ≠ 0) := by
        intro h0; exact (hb0_pows_ne 2 (by omega) (by omega)).1 (sub_eq_zero.mp h0)
      have ha_sub_neg1 : legendreSym p ((a₀ - 1).val : ℤ) = -1 := by
        apply (legendreSym.eq_neg_one_iff p).mpr
        intro hsq
        exact h1 ((legendreSym.eq_one_iff p (by simpa using ha_sub_ne0)).mpr hsq)
      have ha_add_neg1 : legendreSym p ((a₀ + 1).val : ℤ) = -1 := by
        rw [ha_sub_neg1] at hleg_mul; linear_combination -hleg_mul
      rw [ha_sub_neg1, ha_add_neg1]
  have h_leg_a0_plus : legendreSym p ((a₀ + 1).val : ℤ) =
      legendreSym p (b₀.val : ℤ) * legendreSym p (c₀.val : ℤ) := by
    have h_or : a₀ + 1 = b₀ * c₀ ∨ a₀ + 1 = -(b₀ * c₀) := sq_eq_sq_iff_eq_or_eq_neg.mp ha0_plus_sq
    have h_bc_ne0 : ((b₀ * c₀ : ZMod p) ≠ 0) := mul_ne_zero hb0_ne0 hc0_ne0
    have h_ap_ne0 : ((a₀ + 1 : ZMod p) ≠ 0) := fun h0 =>
      (hb0_pows_ne 2 (by omega) (by omega)).2 (add_eq_zero_iff_eq_neg.mp h0)
    have hsq_iff : IsSquare (((a₀ + 1).val : ℤ) : ZMod p) ↔
        IsSquare (((((b₀.val : ℤ) * (c₀.val : ℤ) : ℤ)) : ZMod p)) := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rcases h_or with h | h
      · rw [h]
      · rw [h]
        constructor <;> rintro ⟨w, hw⟩
        · refine ⟨a₀ * w, ?_⟩
          calc b₀ * c₀ = -(-(b₀ * c₀)) := by ring
            _ = -(w * w) := by rw [← hw]
            _ = a₀ ^ 2 * (w * w) := by rw [ha0_sq]; ring
            _ = (a₀ * w) * (a₀ * w) := by ring
        · refine ⟨a₀ * w, ?_⟩
          calc -(b₀ * c₀) = -(w * w) := by rw [← hw]
            _ = a₀ ^ 2 * (w * w) := by rw [ha0_sq]; ring
            _ = (a₀ * w) * (a₀ * w) := by ring
    have h_mul_ne0 : ((((b₀.val : ℤ) * (c₀.val : ℤ) : ℤ)) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h_bc_ne0
    have h_ap_z : (((a₀ + 1).val : ℤ) : ZMod p) ≠ 0 := by simpa using h_ap_ne0
    rw [← legendreSym.mul]
    by_cases hsq : IsSquare (((a₀ + 1).val : ℤ) : ZMod p)
    · rw [(legendreSym.eq_one_iff p h_ap_z).mpr hsq,
        (legendreSym.eq_one_iff p h_mul_ne0).mpr (hsq_iff.mp hsq)]
    · rw [(legendreSym.eq_neg_one_iff p).mpr hsq,
        (legendreSym.eq_neg_one_iff p).mpr (fun hs => hsq (hsq_iff.mpr hs))]
  have h_leg_r : ((-1 : ℤ) ^ r p : ZMod p) = (legendreSym p (c₀.val : ℤ) : ZMod p) := by
    have hpow_N : ((legendreSym p ((a₀ - 1).val : ℤ) : ℤ) : ZMod p) = (-1 : ZMod p) ^ (N₁ + N₂) := by
      rw [legendreSym.eq_pow, hp_div2, hN_pow_eq]; push_cast; simp
    have hpow_b : ((legendreSym p (b₀.val : ℤ) : ℤ) : ZMod p) = (-1 : ZMod p) ^ k := by
      rw [legendreSym.eq_pow, hp_div2]; push_cast; simp only [ZMod.natCast_zmod_val]
      rw [show h = 4 * k by omega, pow_mul, hb0_4]
    have hneg_r : ((-1 : ℤ) ^ r p : ZMod p) = (-1 : ZMod p) ^ (k + (N₁ + N₂)) := by
      push_cast
      rw [neg_one_pow_eq_pow_mod_two (n := r p), hr_parity, ← neg_one_pow_eq_pow_mod_two]
    rw [hneg_r, pow_add, ← hpow_b, ← hpow_N, h_leg_a0_sub, h_leg_a0_plus]
    push_cast
    have h_leg_b_sq : (legendreSym p (b₀.val : ℤ)) ^ 2 = 1 := by
      have hb_ne0 : ((b₀.val : ℤ) : ZMod p) ≠ 0 := by simpa using hb0_ne0
      by_cases hsq : IsSquare ((b₀.val : ℤ) : ZMod p)
      · rw [(legendreSym.eq_one_iff p hb_ne0).mpr hsq]; ring
      · rw [(legendreSym.eq_neg_one_iff p).mpr hsq]; ring
    calc ((legendreSym p (b₀.val : ℤ) : ZMod p)) *
          ((legendreSym p (b₀.val : ℤ) : ZMod p) * (legendreSym p (c₀.val : ℤ) : ZMod p))
        = ((legendreSym p (b₀.val : ℤ) ^ 2 : ℤ) : ZMod p) * (legendreSym p (c₀.val : ℤ) : ZMod p) := by
            push_cast; ring
      _ = (legendreSym p (c₀.val : ℤ) : ZMod p) := by rw [h_leg_b_sq]; simp
  have hc0_z : ((c₀.val : ℤ) : ZMod p) ≠ 0 := by simpa using hc0_ne0
  have h_r_iff_c0 : r p % 2 = 0 ↔ IsSquare c₀ := by
    have h_ne_neg1_1 : (-1 : ZMod p) ≠ 1 := by
      intro h1'; have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -h1'
      rw [ZMod.natCast_eq_zero_iff] at h20; have := Nat.le_of_dvd (by norm_num) h20; omega
    have h_c0_sq : IsSquare ((c₀.val : ℤ) : ZMod p) ↔ IsSquare c₀ := by
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Int.cast_neg, Int.cast_one] at h_leg_r
    rcases Nat.mod_two_eq_zero_or_one (r p) with hr0 | hr1 <;>
    by_cases hsq : IsSquare c₀
    · exact ⟨fun _ => hsq, fun _ => hr0⟩
    · exfalso
      rw [neg_one_pow_eq_pow_mod_two, hr0, pow_zero] at h_leg_r
      rw [(legendreSym.eq_neg_one_iff p).mpr (fun hs => hsq (h_c0_sq.mp hs))] at h_leg_r
      exact h_ne_neg1_1 (by simpa using h_leg_r.symm)
    · exfalso
      rw [neg_one_pow_eq_pow_mod_two, hr1, pow_one] at h_leg_r
      rw [(legendreSym.eq_one_iff p hc0_z).mpr (h_c0_sq.mpr hsq)] at h_leg_r
      exact h_ne_neg1_1 (by simpa using h_leg_r)
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h hsq⟩
  rw [h_r_iff_c0]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(y.val : ℤ), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [show y ^ 4 = (y * y) ^ 2 by ring, ← hy, hc0_sq]
  · rintro ⟨x, hx⟩
    rw [← ZMod.intCast_eq_intCast_iff] at hx
    push_cast at hx
    have hsq_eq : ((x : ZMod p) ^ 2) ^ 2 = c₀ ^ 2 := by
      rw [← pow_mul, hc0_sq]; simpa using hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h1
    · exact ⟨(x : ZMod p), by rw [← sq]; exact h1.symm⟩
    · refine ⟨a₀ * (x : ZMod p), ?_⟩
      calc c₀ = -(-(c₀)) := by ring
        _ = -((x : ZMod p) ^ 2) := by rw [← h1]
        _ = a₀ ^ 2 * (x : ZMod p) ^ 2 := by rw [ha0_sq]; ring
        _ = (a₀ * (x : ZMod p)) * (a₀ * (x : ZMod p)) := by ring

private lemma mod_two_of_add_eq {A B C k : ℕ} (h1 : A = B + C) (h2 : A % 2 = k % 2) :
    B % 2 = (k + C) % 2 := by
  omega

private lemma mod8_complex_sign {p b : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (QuadReps QuadReps_cross : Finset ℕ)
    (φ ψ : ℕ → ℕ)
    (hψ_def : ∀ i, ψ i = R (b * i) p)
    (hφ_eq_b2 : ∀ i, φ i = R (b ^ 2 * i) p)
    (hψ_3 : ∀ i, φ (ψ i) = R (b ^ 3 * i) p)
    (Δ : ℕ → ℝ)
    (hΔ_def : ∀ x, Δ x =
      (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
      (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)))
    (hP_neg_iff : (∏ x ∈ QuadReps, (16 * Δ x)) < 0 ↔ QuadReps_cross.card % 2 = 1)
    (hr₁_bij : Set.BijOn (fun xr : ℕ × Fin 4 =>
      R ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4))
      (Icc 1 ((p - 1) / 2)))
    (hr₂_bij : Set.BijOn (fun xr : ℕ × Fin 4 =>
      R ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val p)
      ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℕ × Fin 4)) : Set (ℕ × Fin 4))
      (Icc 1 ((p - 1) / 2))) :
    QuadReps_cross.card % 2 =
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card) % 2 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  set h := (p - 1) / 2
  let b₀ : ZMod p := (b : ZMod p)
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ Finset.univ
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let r₁ : ℕ × Fin 4 → ℕ := fun xr => R (f₁ xr).val p
  let r₂ : ℕ × Fin 4 → ℕ := fun xr => R (f₂ xr).val p
  let P_real : ℝ := ∏ x ∈ QuadReps, (16 * Δ x)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hζ : ζ ^ p = 1 := hζ_prim.pow_eq_one
  let e : ZMod p → ℂ := zpowZMod (p := p) ζ
  have he_add : ∀ u v, e (u + v) = e u * e v := fun u v => zpowZMod_add hp0 hζ u v
  have he_zero : e 0 = 1 := zpowZMod_zero
  have he_prod : ∀ {α : Type} (S : Finset α) (g : α → ZMod p),
      (∏ a ∈ S, e (g a)) = e (∑ a ∈ S, g a) := by
    intro α S g
    induction S using Finset.cons_induction with
    | empty => simp [he_zero]
    | cons a S ha ih => rw [Finset.prod_cons, Finset.sum_cons, he_add, ih]
  have he_zmod_cos : ∀ u : ℕ, (2 * (Real.cos (2 * Real.pi * (u : ℝ) / p) : ℂ)) =
      e (u : ZMod p) + e (-(u : ZMod p)) := by
    intro u; exact two_cos_eq_zpowZMod hp0 u
  have he_R_cos : ∀ z : ℕ, (e (R z p : ZMod p) + e (-(R z p : ZMod p))) =
      e (z : ZMod p) + e (-(z : ZMod p)) := by
    intro z
    rcases R_zmod_eq (k := z) hp0 with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  have hΔ_complex : ∀ x : ℕ, (16 * Δ x : ℂ) =
      e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
        (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1)) := by
    intro x
    have h16 : (16 * Δ x : ℂ) =
        (2 * (Real.cos (2 * Real.pi * (x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (ψ x : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (φ x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (ψ x : ℝ) / p) : ℂ)) *
        (2 * (Real.cos (2 * Real.pi * (φ x : ℝ) / p) : ℂ) - 2 * (Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) : ℂ)) := by
      rw [hΔ_def x]; push_cast; ring
    rw [h16, he_zmod_cos x, he_zmod_cos (ψ x), he_zmod_cos (φ (ψ x)), he_zmod_cos (φ x)]
    have h_ψ : e (ψ x : ZMod p) + e (-(ψ x : ZMod p)) =
        e (b₀ * (x : ZMod p)) + e (-(b₀ * (x : ZMod p))) := by
      rw [hψ_def x, he_R_cos (b * x)]; push_cast; rfl
    have h_φ : e (φ x : ZMod p) + e (-(φ x : ZMod p)) =
        e (b₀ ^ 2 * (x : ZMod p)) + e (-(b₀ ^ 2 * (x : ZMod p))) := by
      rw [hφ_eq_b2, he_R_cos (b ^ 2 * x)]; push_cast; rfl
    have h_φψ : e (φ (ψ x) : ZMod p) + e (-(φ (ψ x) : ZMod p)) =
        e (b₀ ^ 3 * (x : ZMod p)) + e (-(b₀ ^ 3 * (x : ZMod p))) := by
      rw [hψ_3, he_R_cos (b ^ 3 * x)]; push_cast; rfl
    rw [h_ψ, h_φ, h_φψ]
    rw [two_cos_sub_two_cos hp0 _ _, two_cos_sub_two_cos hp0 _ _,
      two_cos_sub_two_cos hp0 _ _, two_cos_sub_two_cos hp0 _ _]
    change _ = e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
        (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1))
    rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have hf1_0 : f₁ (x, 0) = b₀ * x - x := by dsimp only [f₁]; simp; ring
    have hf1_1 : f₁ (x, 1) = b₀ * x - b₀ ^ 2 * x := by dsimp only [f₁]; simp; ring
    have hf1_2 : f₁ (x, 2) = b₀ ^ 3 * x - b₀ ^ 2 * x := by dsimp only [f₁]; simp; ring
    have hf1_3 : f₁ (x, 3) = b₀ ^ 3 * x + x := by
      dsimp only [f₁]; simp
      calc (x : ZMod p) * (b₀ - 1) * (-b₀) ^ 3
          = (x : ZMod p) * (-(b₀ ^ 4) + b₀ ^ 3) := by ring
        _ = (x : ZMod p) * (-(-1) + b₀ ^ 3) := by rw [hb0_4]
        _ = b₀ ^ 3 * x + x := by ring
    have hf2_0 : f₂ (x, 0) = b₀ * x + x := by dsimp only [f₂]; simp; ring
    have hf2_1 : f₂ (x, 1) = b₀ * x + b₀ ^ 2 * x := by dsimp only [f₂]; simp; ring
    have hf2_2 : f₂ (x, 2) = b₀ ^ 3 * x + b₀ ^ 2 * x := by dsimp only [f₂]; simp; ring
    have hf2_3 : f₂ (x, 3) = b₀ ^ 3 * x - x := by
      dsimp only [f₂]; simp
      calc (x : ZMod p) * (b₀ + 1) * b₀ ^ 3
          = (x : ZMod p) * (b₀ ^ 4 + b₀ ^ 3) := by ring
        _ = (x : ZMod p) * (-1 + b₀ ^ 3) := by rw [hb0_4]
        _ = b₀ ^ 3 * x - x := by ring
    rw [hf1_0, hf1_1, hf1_2, hf1_3, hf2_0, hf2_1, hf2_2, hf2_3]
    have hpre : (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) =
        e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) := by
      rw [show (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) =
        e (-(b₀ * x)) * e (-(b₀ ^ 3 * x)) * e (-(b₀ * x)) * e (-(b₀ ^ 3 * x)) by ring]
      rw [← he_add, ← he_add, ← he_add]
      congr 1; ring
    calc (-e (-(b₀ * x)) * (e (b₀ * x - x) - 1) * (e (b₀ * x + x) - 1)) *
          (-e (-(b₀ ^ 3 * x)) * (e (b₀ ^ 3 * x - x) - 1) * (e (b₀ ^ 3 * x + x) - 1)) *
          (-e (-(b₀ * x)) * (e (b₀ * x - b₀ ^ 2 * x) - 1) * (e (b₀ * x + b₀ ^ 2 * x) - 1)) *
          (-e (-(b₀ ^ 3 * x)) * (e (b₀ ^ 3 * x - b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x + b₀ ^ 2 * x) - 1))
        = ((-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x))) * (-e (-(b₀ * x))) * (-e (-(b₀ ^ 3 * x)))) *
            ((e (b₀ * x - x) - 1) * (e (b₀ * x - b₀ ^ 2 * x) - 1) *
              (e (b₀ ^ 3 * x - b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x + x) - 1)) *
            ((e (b₀ * x + x) - 1) * (e (b₀ * x + b₀ ^ 2 * x) - 1) *
              (e (b₀ ^ 3 * x + b₀ ^ 2 * x) - 1) * (e (b₀ ^ 3 * x - x) - 1)) := by ring
      _ = e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) * _ * _ := by rw [hpre]
  let inv₁ : ℕ → ℕ × Fin 4 := fun r =>
    if hr : r ∈ Icc 1 h then Classical.choose (hr₁_bij.surjOn hr) else (0, 0)
  let inv₂ : ℕ → ℕ × Fin 4 := fun r =>
    if hr : r ∈ Icc 1 h then Classical.choose (hr₂_bij.surjOn hr) else (0, 0)
  have hinv₁_spec : ∀ r ∈ Icc 1 h, inv₁ r ∈ s₁ ∧ r₁ (inv₁ r) = r := by
    intro r hr; dsimp only [inv₁]; rw [dif_pos hr]
    exact Classical.choose_spec (hr₁_bij.surjOn hr)
  have hinv₂_spec : ∀ r ∈ Icc 1 h, inv₂ r ∈ s₁ ∧ r₂ (inv₂ r) = r := by
    intro r hr; dsimp only [inv₂]; rw [dif_pos hr]
    exact Classical.choose_spec (hr₂_bij.surjOn hr)
  have hinv₁_r₁ : ∀ xr ∈ s₁, inv₁ (r₁ xr) = xr := by
    intro xr hxr
    have hr := hr₁_bij.mapsTo hxr
    have hspec := hinv₁_spec (r₁ xr) hr
    exact hr₁_bij.injOn hspec.1 hxr hspec.2
  have hinv₂_r₂ : ∀ xr ∈ s₁, inv₂ (r₂ xr) = xr := by
    intro xr hxr
    have hr := hr₂_bij.mapsTo hxr
    have hspec := hinv₂_spec (r₂ xr) hr
    exact hr₂_bij.injOn hspec.1 hxr hspec.2
  let u₁ : ℕ → ZMod p := fun r => f₁ (inv₁ r)
  let u₂ : ℕ → ZMod p := fun r => f₂ (inv₂ r)
  have hR_zmod_side : ∀ (u : ZMod p) (r : ℕ), r ∈ Icc 1 h → R u.val p = r →
      (¬ h < u.val → u = (r : ZMod p)) ∧ (h < u.val → u = -(r : ZMod p)) := by
    intro u r hr hRu
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have hu_lt : u.val < p := ZMod.val_lt u
    have hu_ne0 : u.val ≠ 0 := by
      intro h0; rw [h0] at hRu; dsimp only [R] at hRu; simp at hRu; omega
    constructor
    · intro hle
      have hRu' : R u.val p = u.val := R_eq_self (by omega) hp_odd
      rw [hRu'] at hRu
      rw [← hRu, ZMod.natCast_zmod_val]
    · intro hgt
      have hRu' : R u.val p = p - u.val := by
        dsimp only [R]; rw [Nat.mod_eq_of_lt hu_lt, min_eq_right (by omega)]
      rw [hRu'] at hRu
      have hsum : u.val + r = p := by omega
      have hsum_z : u + (r : ZMod p) = 0 := by
        calc u + (r : ZMod p) = (u.val : ZMod p) + (r : ZMod p) := by rw [ZMod.natCast_zmod_val]
          _ = ((u.val + r : ℕ) : ZMod p) := by push_cast; ring
          _ = (p : ZMod p) := by rw [hsum]
          _ = 0 := ZMod.natCast_self p
      exact eq_neg_of_add_eq_zero_left hsum_z
  have hu₁_R : ∀ r ∈ Icc 1 h, R (u₁ r).val p = r := fun r hr => (hinv₁_spec r hr).2
  have hu₂_R : ∀ r ∈ Icc 1 h, R (u₂ r).val p = r := fun r hr => (hinv₂_spec r hr).2
  have hpair_prod : ∀ r ∈ Icc 1 h,
      (e (u₁ r) - 1) * (e (u₂ r) - 1) =
        (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1) *
          ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by
    intro r hr
    have hr1 := (mem_Icc.mp hr).1; have hr2 := (mem_Icc.mp hr).2
    have h1 := hR_zmod_side (u₁ r) r hr (hu₁_R r hr)
    have h2 := hR_zmod_side (u₂ r) r hr (hu₂_R r hr)
    have hζ_pr : ζ ^ r * ζ ^ (p - r) = 1 := by
      have hrp : r ≤ p := le_trans hr2 (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
      rw [← pow_add, Nat.add_sub_cancel' hrp, hζ]
    have he_pos : e (r : ZMod p) = ζ ^ r := zpowZMod_natCast hp0 hζ r
    have he_neg : e (-(r : ZMod p)) = ζ ^ (p - r) := by
      dsimp only [e]
      rw [zpowZMod_neg hp0 hζ]
      change (e (r : ZMod p))⁻¹ = ζ ^ (p - r)
      rw [he_pos]
      exact (eq_inv_of_mul_eq_one_left (mul_comm (ζ ^ r) (ζ ^ (p - r)) ▸ hζ_pr)).symm
    by_cases hs1 : h < (u₁ r).val <;> by_cases hs2 : h < (u₂ r).val
    · have hc : h < (u₁ r).val ↔ h < (u₂ r).val := ⟨fun _ => hs2, fun _ => hs1⟩
      rw [if_pos hc, h1.2 hs1, h2.2 hs2, he_neg]
      calc (ζ ^ (p - r) - 1) * (ζ ^ (p - r) - 1)
          = -(1 - ζ ^ (p - r)) * (ζ ^ (p - r) - ζ ^ (p - r) * ζ ^ r) := by
              rw [mul_comm (ζ ^ (p - r)) (ζ ^ r), hζ_pr]; ring
        _ = -ζ ^ (p - r) * ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by ring
    · have hnc : ¬ (h < (u₁ r).val ↔ h < (u₂ r).val) := fun hiff => hs2 (hiff.mp hs1)
      rw [if_neg hnc, h1.2 hs1, h2.1 hs2, he_neg, he_pos]; ring
    · have hnc : ¬ (h < (u₁ r).val ↔ h < (u₂ r).val) := fun hiff => hs1 (hiff.mpr hs2)
      rw [if_neg hnc, h1.1 hs1, h2.2 hs2, he_pos, he_neg]; ring
    · have hc : h < (u₁ r).val ↔ h < (u₂ r).val := ⟨fun ha => absurd ha hs1, fun ha => absurd ha hs2⟩
      rw [if_pos hc, h1.1 hs1, h2.1 hs2, he_pos]
      calc (ζ ^ r - 1) * (ζ ^ r - 1)
          = -(1 - ζ ^ r) * (ζ ^ r - ζ ^ r * ζ ^ (p - r)) := by rw [hζ_pr]; ring
        _ = -ζ ^ r * ((1 - ζ ^ r) * (1 - ζ ^ (p - r))) := by ring
  let same_sign : ℕ := ((Icc 1 h).filter (fun r => h < (u₁ r).val ↔ h < (u₂ r).val)).card
  have hP_complex : (P_real : ℂ) = (-1 : ℂ) ^ same_sign *
      e ((∑ x ∈ QuadReps, (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p))) +
         (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0))) *
      (p : ℂ) := by
    have hP_cast : (P_real : ℂ) = ∏ x ∈ QuadReps, (16 * Δ x : ℂ) := by
      dsimp only [P_real]; push_cast; rfl
    rw [hP_cast]
    have hcongr : (∏ x ∈ QuadReps, (16 * Δ x : ℂ)) =
        ∏ x ∈ QuadReps, (e (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p)) *
          (∏ r : Fin 4, (e (f₁ (x, r)) - 1)) * (∏ r : Fin 4, (e (f₂ (x, r)) - 1))) :=
      Finset.prod_congr rfl (fun x _ => hΔ_complex x)
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      he_prod QuadReps (fun x : ℕ => -2 * (b₀ + b₀ ^ 3) * (x : ZMod p))]
    have hp1_eq : (∏ x ∈ QuadReps, ∏ r : Fin 4, (e (f₁ (x, r)) - 1)) =
        ∏ r ∈ Icc 1 h, (e (u₁ r) - 1) := by
      rw [← Finset.prod_product']
      change (∏ xr ∈ s₁, (e (f₁ xr) - 1)) = ∏ r ∈ Icc 1 h, (e (u₁ r) - 1)
      refine Finset.prod_bij (fun xr _ => r₁ xr) (fun xr hxr => hr₁_bij.mapsTo hxr)
        (fun xr₁ h1 xr₂ h2 heq => hr₁_bij.injOn h1 h2 heq)
        (fun r hr => ⟨inv₁ r, (hinv₁_spec r hr).1, (hinv₁_spec r hr).2⟩)
        (fun xr hxr => by dsimp only [u₁]; rw [hinv₁_r₁ xr hxr])
    have hp2_eq : (∏ x ∈ QuadReps, ∏ r : Fin 4, (e (f₂ (x, r)) - 1)) =
        ∏ r ∈ Icc 1 h, (e (u₂ r) - 1) := by
      rw [← Finset.prod_product']
      change (∏ xr ∈ s₁, (e (f₂ xr) - 1)) = ∏ r ∈ Icc 1 h, (e (u₂ r) - 1)
      refine Finset.prod_bij (fun xr _ => r₂ xr) (fun xr hxr => hr₂_bij.mapsTo hxr)
        (fun xr₁ h1 xr₂ h2 heq => hr₂_bij.injOn h1 h2 heq)
        (fun r hr => ⟨inv₂ r, (hinv₂_spec r hr).1, (hinv₂_spec r hr).2⟩)
        (fun xr hxr => by dsimp only [u₂]; rw [hinv₂_r₂ xr hxr])
    rw [hp1_eq, hp2_eq, mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_pair : (∏ r ∈ Icc 1 h, (e (u₁ r) - 1) * (e (u₂ r) - 1)) =
        (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) *
        (∏ r ∈ Icc 1 h, ((1 - ζ ^ r) * (1 - ζ ^ (p - r)))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hpair_prod
    have hsign_prod : (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) =
        (-1 : ℂ) ^ same_sign *
          e (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0)) := by
      have hsplit : (∏ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then -e (u₁ r) else 1)) =
          ∏ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then (-1 : ℂ) else 1) *
            e (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0)) := by
        apply Finset.prod_congr rfl; intro r _
        split_ifs <;> simp [he_zero]
      rw [hsplit, Finset.prod_mul_distrib, he_prod]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hzeta_prod : (∏ r ∈ Icc 1 h, ((1 - ζ ^ r) * (1 - ζ ^ (p - r)))) = (p : ℂ) := by
      rw [Finset.prod_mul_distrib]
      have htop : (∏ r ∈ Icc 1 h, (1 - ζ ^ (p - r))) = ∏ j ∈ Icc (h + 1) (p - 1), (1 - ζ ^ j) := by
        refine Finset.prod_bij (fun r _ => p - r) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r₁ h1 r₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      rw [htop, ← Finset.prod_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
        rw [Finset.mem_Icc] at h1 h2; omega))]
      have hunion : Icc 1 h ∪ Icc (h + 1) (p - 1) = Ico 1 p := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hunion]
      exact prod_one_sub_zeta_pow hp_prime hζ_prim
    rw [hprod_pair, hsign_prod, hzeta_prod, he_add]
    ring
  set E : ZMod p := (∑ x ∈ QuadReps, (-2 * (b₀ + b₀ ^ 3) * (x : ZMod p))) +
    (∑ r ∈ Icc 1 h, (if (h < (u₁ r).val ↔ h < (u₂ r).val) then u₁ r else 0))
  have heE_eq1 : e E = 1 := by
    have he_norm : ‖e E‖ = 1 := by
      dsimp only [e, zpowZMod, ζ]
      rw [← Complex.exp_nat_mul]
      have hre : ((E.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / p) =
          ↑((E.val : ℝ) * (2 * Real.pi / p)) * Complex.I := by
        push_cast; ring
      rw [hre, Complex.norm_exp_ofReal_mul_I]
    have hP_norm : |P_real| = (p : ℝ) := by
      have h1 : ‖(P_real : ℂ)‖ = |(P_real : ℝ)| := Complex.norm_real P_real
      rw [← h1, hP_complex, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        he_norm, one_mul, Complex.norm_natCast]
    have hP_cases : P_real = (p : ℝ) ∨ P_real = -(p : ℝ) := abs_eq (by positivity) |>.mp hP_norm
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hP_div : (-1 : ℂ) ^ same_sign * e E = 1 ∨ (-1 : ℂ) ^ same_sign * e E = -1 := by
      rcases hP_cases with h | h
      · left; apply mul_right_cancel₀ hp_ne; rw [← hP_complex, h]; simp
      · right; apply mul_right_cancel₀ hp_ne; rw [← hP_complex, h]; simp
    have heE_cases : e E = 1 ∨ e E = -1 := by
      rcases hP_div with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one same_sign with hs | hs <;>
      rw [neg_one_pow_eq_pow_mod_two, hs] at h
      · left; simpa using h
      · right; linear_combination -h
      · right; simpa using h
      · left; linear_combination -h
    rcases heE_cases with h | h
    · exact h
    · exfalso
      have he_pow_p : (e E) ^ p = 1 := by
        dsimp only [e, zpowZMod]; rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      rw [h, (Nat.odd_iff.mpr hp_odd).neg_one_pow] at he_pow_p
      norm_num at he_pow_p
  have hP_real_eq : P_real = (-1 : ℝ) ^ same_sign * p := by
    apply Complex.ofReal_injective
    rw [hP_complex, heE_eq1, mul_one]
    push_cast; rfl
  have hQuad_cross_parity : QuadReps_cross.card % 2 = same_sign % 2 := by
    have hneg_iff : P_real < 0 ↔ same_sign % 2 = 1 := by
      rw [hP_real_eq]
      exact neg_one_pow_mul_neg_iff (n := same_sign) (Nat.cast_pos.mpr hp0)
    have hiff := hP_neg_iff.symm.trans hneg_iff
    rcases Nat.mod_two_eq_zero_or_one QuadReps_cross.card with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one same_sign with h2 | h2
    · rw [h1, h2]
    · exfalso; have h1' := hiff.mpr h2; rw [h1] at h1'; exact Nat.zero_ne_one h1'
    · exfalso; have h2' := hiff.mp h1; rw [h2] at h2'; exact Nat.zero_ne_one h2'
    · rw [h1, h2]
  let N₁ : ℕ := (s₁.filter (fun xr => h < (f₁ xr).val)).card
  let N₂ : ℕ := (s₁.filter (fun xr => h < (f₂ xr).val)).card
  have hN1_eq : N₁ = ((Icc 1 h).filter (fun r => h < (u₁ r).val)).card := by
    dsimp only [N₁]
    refine Finset.card_bij (fun xr _ => r₁ xr) ?_ ?_ ?_
    · intro xr hxr
      rw [Finset.mem_filter] at hxr ⊢
      refine ⟨hr₁_bij.mapsTo hxr.1, ?_⟩
      dsimp only [u₁]; rw [hinv₁_r₁ xr hxr.1]; exact hxr.2
    · intro xr₁ h1 xr₂ h2 heq
      exact hr₁_bij.injOn (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨inv₁ r, Finset.mem_filter.mpr ⟨(hinv₁_spec r hr.1).1, hr.2⟩, (hinv₁_spec r hr.1).2⟩
  have hN2_eq : N₂ = ((Icc 1 h).filter (fun r => h < (u₂ r).val)).card := by
    dsimp only [N₂]
    refine Finset.card_bij (fun xr _ => r₂ xr) ?_ ?_ ?_
    · intro xr hxr
      rw [Finset.mem_filter] at hxr ⊢
      refine ⟨hr₂_bij.mapsTo hxr.1, ?_⟩
      dsimp only [u₂]; rw [hinv₂_r₂ xr hxr.1]; exact hxr.2
    · intro xr₁ h1 xr₂ h2 heq
      exact hr₂_bij.injOn (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 heq
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨inv₂ r, Finset.mem_filter.mpr ⟨(hinv₂_spec r hr.1).1, hr.2⟩, (hinv₂_spec r hr.1).2⟩
  have hsame_parity : same_sign % 2 = (N₁ + N₂) % 2 := by
    rw [hN1_eq, hN2_eq]
    have htot : (∑ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then 1 else 0) +
        (if h < (u₁ r).val then 1 else 0) + (if h < (u₂ r).val then 1 else 0))) % 2 =
        (∑ r ∈ Icc 1 h, 1) % 2 := by
      have hz : ((∑ r ∈ Icc 1 h, ((if (h < (u₁ r).val ↔ h < (u₂ r).val) then 1 else 0) +
          (if h < (u₁ r).val then 1 else 0) + (if h < (u₂ r).val then 1 else 0)) : ℕ) : ZMod 2) =
          ((∑ r ∈ Icc 1 h, (1 : ℕ) : ℕ) : ZMod 2) := by
        push_cast
        apply Finset.sum_congr rfl
        intro r _
        by_cases a1 : h < (u₁ r).val <;> by_cases a2 : h < (u₂ r).val <;> simp [a1, a2] <;> decide
      have h2 := congrArg ZMod.val hz
      simpa only [ZMod.val_natCast] using h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at htot
    have h_card_ite : ∀ (P : ℕ → Prop) [DecidablePred P],
        (∑ r ∈ Icc 1 h, if P r then 1 else 0) = ((Icc 1 h).filter P).card := by
      intro P _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h_card_ite, h_card_ite, h_card_ite] at htot
    change (same_sign + ((Icc 1 h).filter (fun r => h < (u₁ r).val)).card +
      ((Icc 1 h).filter (fun r => h < (u₂ r).val)).card) % 2 = (h + 1 - 1) % 2 at htot
    have hh_even : (h + 1 - 1) % 2 = 0 := by omega
    rw [hh_even] at htot
    have h_m : ∀ {a b c : ℕ}, (a + b + c) % 2 = 0 → a % 2 = (b + c) % 2 := fun hh => by omega
    exact h_m htot
  rw [hQuad_cross_parity, hsame_parity]

private lemma case_mod8_eq_1_with_ba {p b a : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1)
    (hb1 : 1 ≤ b) (hb2 : b ≤ (p - 1) / 2) (hb_cop : Nat.Coprime b p)
    (hb0_4 : (b : ZMod p) ^ 4 = -1)
    (ha_eq : a = R (b ^ 2) p)
    (_ha1 : 1 ≤ a) (_ha2 : a ≤ (p - 1) / 2) (ha_cop : Nat.Coprime a p)
    (ha_sq : (a : ZMod p) ^ 2 = -1) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp1 : p % 4 = 1 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by
      intro h9
      rw [h9] at hp_prime
      norm_num at hp_prime
    omega
  set h := (p - 1) / 2
  set m := (p - 1) / 4
  set k := (p - 1) / 8
  have hk0 : 0 < k := by omega
  let b₀ : ZMod p := (b : ZMod p)
  have hb0_ne0 : b₀ ≠ 0 := by
    intro h0; dsimp only [b₀] at h0; rw [h0, zero_pow (by norm_num)] at hb0_4
    exact one_ne_zero (neg_eq_zero.mp hb0_4.symm)
  let a₀ : ZMod p := b₀ ^ 2
  have ha0_sq : a₀ ^ 2 = -1 := by dsimp only [a₀]; rw [← pow_mul]; exact hb0_4
  have hb0_pows_ne : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → b₀ ^ r ≠ 1 ∧ b₀ ^ r ≠ -1 := by
    intro r hr1 hr3
    have hsq_ne : a₀ ≠ 1 ∧ a₀ ≠ -1 := by
      constructor <;> intro h1
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20
        omega
      · have : (-1 : ZMod p) = 1 := by rw [← ha0_sq, h1]; ring
        have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
        rw [ZMod.natCast_eq_zero_iff] at h20
        have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20
        omega
    interval_cases r
    · constructor <;> intro h1
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, one_pow]
      · apply hsq_ne.1; dsimp only [a₀]; rw [pow_one] at h1; rw [h1, neg_one_sq]
    · exact hsq_ne
    · constructor <;> intro h1
      · have h3 : b₀ = -1 := by
          calc b₀ = b₀ * 1 := (mul_one _).symm
            _ = b₀ * b₀ ^ 3 := by rw [h1]
            _ = b₀ ^ 4 := by ring
            _ = -1 := hb0_4
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, neg_one_sq]
      · have h3 : b₀ = 1 := by
          calc b₀ = -b₀ * (-1) := by ring
            _ = -b₀ * b₀ ^ 3 := by rw [h1]
            _ = -(b₀ ^ 4) := by ring
            _ = -(-1) := by rw [hb0_4]
            _ = 1 := by ring
        apply hsq_ne.1; dsimp only [a₀]; rw [h3, one_pow]
  -- Step 2: φ and ψ orbit properties
  let φ : ℕ → ℕ := fun i => R (a * i) p
  let ψ : ℕ → ℕ := fun i => R (b * i) p
  have hφ_eq_b2 : ∀ i, φ i = R (b ^ 2 * i) p := by
    intro i; dsimp only [φ]; rw [ha_eq]; exact R_mul_R_left hp0 hp_odd
  have hφ_mem : ∀ i ∈ Icc 1 h, φ i ∈ Icc 1 h := by
    intro i hi
    show φ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := ha_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hψ_mem : ∀ i ∈ Icc 1 h, ψ i ∈ Icc 1 h := by
    intro i hi
    show ψ i ∈ Icc 1 ((p - 1) / 2)
    apply R_mem_Icc hp_odd hp0
    intro hd
    have hpi := hb_cop.symm.dvd_of_dvd_mul_left hd
    have hi1 := (mem_Icc.mp hi).1; have hi2 := (mem_Icc.mp hi).2
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpi (by omega)) (by omega)
  have hφ_invol : ∀ i ∈ Icc 1 h, φ (φ i) = i := by
    intro i hi
    have h2_mem := hφ_mem _ (hφ_mem i hi)
    have heq_mul : φ (φ i) = R (a * (a * i)) p := by
      dsimp only [φ]; exact R_mul_R_right hp0 hp_odd
    have hrz : (R (a * (a * i)) p : ZMod p) = (i : ZMod p) ∨
        (R (a * (a * i)) p : ZMod p) = -(i : ZMod p) := by
      rcases R_zmod_eq (k := a * (a * i)) hp0 with hr | hr <;> rw [hr]
      · right; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
      · left; push_cast; rw [← mul_assoc, ← sq, ha_sq]; ring
    rw [← heq_mul] at hrz
    exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp h2_mem).1 (by have := (mem_Icc.mp h2_mem).2; omega)
      (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hp_odd hrz
  have hφ_ne : ∀ i ∈ Icc 1 h, φ i ≠ i := by
    intro i hi heq
    have hRi : R i p = i := R_eq_self (by have := (mem_Icc.mp hi).2; omega) hp_odd
    have hR_eq : R (a * i) p = R i p := by dsimp only [φ] at heq; rw [heq, hRi]
    have hz := (R_eq_iff_zmod hp0 hp_odd).mp hR_eq
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    rcases hz with h1 | h1
    · have ha1' : (a : ZMod p) = 1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', one_pow]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20; omega
    · have ha1' : (a : ZMod p) = -1 := by apply mul_right_cancel₀ hi0; push_cast at h1; linear_combination h1
      have : (-1 : ZMod p) = 1 := by rw [← ha_sq, ha1', neg_one_sq]
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by norm_num; linear_combination -this
      rw [ZMod.natCast_eq_zero_iff] at h20
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h20; omega
  have hψ_sq : ∀ i, ψ (ψ i) = φ i := by
    intro i; dsimp only [ψ]; rw [R_mul_R_right hp0 hp_odd, ← mul_assoc, ← sq, hφ_eq_b2]
  have hψ_comm : ∀ i, ψ (φ i) = φ (ψ i) := by
    intro i; dsimp only [ψ]; rw [hφ_eq_b2, hφ_eq_b2, R_mul_R_right hp0 hp_odd, R_mul_R_right hp0 hp_odd]
    rw [mul_left_comm]
  have hψ_3 : ∀ i, φ (ψ i) = R (b ^ 3 * i) p := by
    intro i; rw [hφ_eq_b2]; dsimp only [ψ]; rw [R_mul_R_right hp0 hp_odd, ← mul_assoc, show b ^ 2 * b = b ^ 3 by ring]
  have hf_inv : ∀ i ∈ Icc 1 h, R (φ i ^ 4) p = R (i ^ 4) p := by
    intro i _
    dsimp only [φ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    left; push_cast; rw [mul_pow, show (a : ZMod p) ^ 4 = ((a : ZMod p) ^ 2) ^ 2 by ring, ha_sq]; ring
  have hf_psi : ∀ i, R (ψ i ^ 4) p = R (i ^ 4) p := by
    intro i
    dsimp only [ψ]
    rw [R_pow_four_of_R_eq hp0 hp_odd (R_eq_self (R_le_half hp_odd hp0) hp_odd)]
    rw [R_eq_iff_zmod hp0 hp_odd]
    right; push_cast; rw [mul_pow]; change b₀ ^ 4 * (i : ZMod p) ^ 4 = _; rw [hb0_4]; ring
  have h_quad_eq_iff : ∀ x y, x ∈ Icc 1 h → y ∈ Icc 1 h →
      (R (x ^ 4) p = R (y ^ 4) p ↔
        y = x ∨ y = ψ x ∨ y = φ x ∨ y = φ (ψ x)) := by
    intro x y hx hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hy).1; have := (mem_Icc.mp hy).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    have hx0 : (x : ZMod p) ≠ 0 := by
      intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
      have := (mem_Icc.mp hx).1; have := (mem_Icc.mp hx).2
      exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
    constructor
    · intro heq
      rw [R_eq_iff_zmod hp0 hp_odd] at heq
      have hz8 : ((y : ZMod p) / x) ^ 8 = 1 := by
        rcases heq with h4 | h4 <;> push_cast at h4
        · have hdiv : ((y : ZMod p) / x) ^ 4 = 1 := by field_simp; exact h4.symm
          rw [show ((y : ZMod p) / x) ^ 8 = (((y : ZMod p) / x) ^ 4) ^ 2 by ring, hdiv]; ring
        · have hdiv : ((y : ZMod p) / x) ^ 4 = -1 := by field_simp; rw [h4]; ring
          rw [show ((y : ZMod p) / x) ^ 8 = (((y : ZMod p) / x) ^ 4) ^ 2 by ring, hdiv]; ring
      let z := (y : ZMod p) / x
      have hfact : (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) *
          (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3) = 0 := by
        have h1 : (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) = z ^ 4 - 1 := by
          calc (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2)
              = (z ^ 2 - 1) * (z ^ 2 - b₀ ^ 4) := by ring
            _ = (z ^ 2 - 1) * (z ^ 2 + 1) := by rw [hb0_4]; ring
            _ = z ^ 4 - 1 := by ring
        have h2 : (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3) = z ^ 4 + 1 := by
          calc (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)
              = (z ^ 2 - b₀ ^ 2) * (z ^ 2 - b₀ ^ 6) := by ring
            _ = (z ^ 2 - b₀ ^ 2) * (z ^ 2 - b₀ ^ 4 * b₀ ^ 2) := by ring
            _ = (z ^ 2 - b₀ ^ 2) * (z ^ 2 + b₀ ^ 2) := by rw [hb0_4]; ring
            _ = z ^ 4 - b₀ ^ 4 := by ring
            _ = z ^ 4 + 1 := by rw [hb0_4]; ring
        calc (z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2) *
              (z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)
            = ((z - 1) * (z + 1) * (z - b₀ ^ 2) * (z + b₀ ^ 2)) *
              ((z - b₀) * (z + b₀) * (z - b₀ ^ 3) * (z + b₀ ^ 3)) := by ring
          _ = (z ^ 4 - 1) * (z ^ 4 + 1) := by rw [h1, h2]
          _ = z ^ 8 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hz8
      have h_zmod_pow : ∀ r : ℕ, ((y : ZMod p) = b₀ ^ r * x ∨ (y : ZMod p) = -(b₀ ^ r * x)) →
          y = R (b ^ r * x) p := by
        intro r hrz
        have hr_mem : R (b ^ r * x) p ∈ Icc 1 h := by
          show R (b ^ r * x) p ∈ Icc 1 ((p - 1) / 2)
          apply R_mem_Icc hp_odd hp0
          intro hd
          have hzx : (b₀ ^ r * x : ZMod p) = 0 := by
            dsimp only [b₀]
            rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact hd
          rcases mul_eq_zero.mp hzx with hb_z | hx_z
          · exact pow_ne_zero r hb0_ne0 hb_z
          · exact hx0 hx_z
        have hRr := R_zmod_eq (k := b ^ r * x) hp0
        push_cast at hRr
        change (R (b ^ r * x) p : ZMod p) = b₀ ^ r * x ∨ (R (b ^ r * x) p : ZMod p) = -(b₀ ^ r * x) at hRr
        have hz_eq : (y : ZMod p) = (R (b ^ r * x) p : ZMod p) ∨
            (y : ZMod p) = -(R (b ^ r * x) p : ZMod p) := by
          rcases hrz with h1 | h1 <;> rcases hRr with h2 | h2
          · left; rw [h1, h2]
          · right; rw [h1, h2, neg_neg]
          · right; rw [h1, h2]
          · left; rw [h1, h2]
        exact Icc_zmod_eq_or_neg_eq (mem_Icc.mp hy).1 (by have := (mem_Icc.mp hy).2; omega)
          (mem_Icc.mp hr_mem).1 (by have := (mem_Icc.mp hr_mem).2; omega) hp_odd hz_eq
      have hz_mul : ∀ c : ZMod p, (z = c → (y : ZMod p) = c * x) ∧ (z = -c → (y : ZMod p) = -(c * x)) := by
        intro c
        constructor <;> intro hc
        · dsimp only [z] at hc; exact (div_eq_iff hx0).mp hc
        · dsimp only [z] at hc; rw [(div_eq_iff hx0).mp hc]; ring
      simp only [mul_eq_zero] at hfact
      rcases hfact with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · left
        have hy' := h_zmod_pow 0 (Or.inl (by simpa using (hz_mul 1).1 (sub_eq_zero.mp h)))
        rw [pow_zero, one_mul, R_eq_self (by have := (mem_Icc.mp hx).2; omega) hp_odd] at hy'
        exact hy'
      · left
        have hy' := h_zmod_pow 0 (Or.inr (by simpa using (hz_mul 1).2 (add_eq_zero_iff_eq_neg.mp h)))
        rw [pow_zero, one_mul, R_eq_self (by have := (mem_Icc.mp hx).2; omega) hp_odd] at hy'
        exact hy'
      · right; right; left; rw [hφ_eq_b2]; exact h_zmod_pow 2 (Or.inl ((hz_mul (b₀ ^ 2)).1 (sub_eq_zero.mp h)))
      · right; right; left; rw [hφ_eq_b2]; exact h_zmod_pow 2 (Or.inr ((hz_mul (b₀ ^ 2)).2 (add_eq_zero_iff_eq_neg.mp h)))
      · right; left
        have hy' := h_zmod_pow 1 (Or.inl (by simpa using (hz_mul b₀).1 (sub_eq_zero.mp h)))
        rw [pow_one] at hy'; exact hy'
      · right; left
        have hy' := h_zmod_pow 1 (Or.inr (by simpa using (hz_mul b₀).2 (add_eq_zero_iff_eq_neg.mp h)))
        rw [pow_one] at hy'; exact hy'
      · right; right; right; rw [hψ_3]; exact h_zmod_pow 3 (Or.inl ((hz_mul (b₀ ^ 3)).1 (sub_eq_zero.mp h)))
      · right; right; right; rw [hψ_3]; exact h_zmod_pow 3 (Or.inr ((hz_mul (b₀ ^ 3)).2 (add_eq_zero_iff_eq_neg.mp h)))
    · rintro (rfl | rfl | rfl | rfl)
      · rfl
      · exact (hf_psi x).symm
      · exact (hf_inv x hx).symm
      · rw [hf_inv _ (hψ_mem x hx), hf_psi]
  -- Step 3: Reduce r(p) % 2 to (k + QuadReps_cross.card) % 2
  set Reps := (Icc 1 h).filter (fun i => i < φ i)
  set Rpairs := (Reps ×ˢ Reps).filter (fun xy => xy.1 < xy.2)
  set QuadReps := Reps.filter (fun x => x < ψ x ∧ x < φ (ψ x))
  set QuadReps_cross := QuadReps.filter (fun x => min (ψ x) (φ (ψ x)) < φ x ∧ φ x < max (ψ x) (φ (ψ x)))
  have h_inv_r := invCount_eq_mod_two_of_phi_inv h φ (fun i => R (i ^ 4) p) hφ_mem hφ_invol hφ_ne hf_inv
  dsimp only at h_inv_r
  have h_cross_split :
      (Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card =
        (Rpairs.filter (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card +
        (Rpairs.filter (fun xy => R (xy.1 ^ 4) p = R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun xy => R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p)
      (s := Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2))]
    congr 1 <;> [congr 1; congr 1] <;> ext xy <;> simp only [Finset.mem_filter, not_not] <;> tauto
  have h_quad_cross_eq :
      (Rpairs.filter (fun xy => R (xy.1 ^ 4) p = R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card =
        QuadReps_cross.card := by
    refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hxy
      rcases hxy with ⟨⟨⟨hx, hy⟩, hxy_lt⟩, heq4, hcross⟩
      rw [Finset.mem_filter] at hx hy
      have hquad := (h_quad_eq_iff xy.1 xy.2 hx.1 hy.1).mp heq4
      have hφx_ne_y : φ xy.1 ≠ xy.2 := fun h => by rw [← h, hφ_invol xy.1 hx.1] at hy; omega
      have hy_cases : xy.2 = ψ xy.1 ∨ xy.2 = φ (ψ xy.1) := by
        rcases hquad with h | h | h | h
        · omega
        · left; exact h
        · omega
        · right; exact h
      have hxy_min : xy.1 < ψ xy.1 ∧ xy.1 < φ (ψ xy.1) := by
        rcases hy_cases with h | h
        · have hφy : φ xy.2 = φ (ψ xy.1) := by rw [h]
          exact ⟨by omega, by rw [← hφy]; omega⟩
        · have hφy : φ xy.2 = ψ xy.1 := by rw [h, hφ_invol _ (hψ_mem xy.1 hx.1)]
          exact ⟨by rw [← hφy]; omega, by omega⟩
      have hmin_max : min (ψ xy.1) (φ (ψ xy.1)) = xy.2 ∧ max (ψ xy.1) (φ (ψ xy.1)) = φ xy.2 := by
        rcases hy_cases with h | h
        · have hlt : ψ xy.1 < φ (ψ xy.1) := by rw [← h]; exact hy.2
          rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), h]; exact ⟨rfl, rfl⟩
        · have hlt : φ (ψ xy.1) < ψ xy.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem xy.1 hx.1), ← h]
            exact hy.2
          rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), h, hφ_invol _ (hψ_mem xy.1 hx.1)]; exact ⟨rfl, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_filter.mpr hx, hxy_min⟩, by rw [hmin_max.1, hmin_max.2]; exact hcross⟩
    · intro ab hab cd hcd heq
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hab hcd
      rcases hab with ⟨⟨⟨hax, hay⟩, hab_lt⟩, heq4a, _⟩
      rcases hcd with ⟨⟨⟨hcx, hcy⟩, hcd_lt⟩, heq4c, _⟩
      rw [Finset.mem_filter] at hax hay hcx hcy
      have hqa := (h_quad_eq_iff ab.1 ab.2 hax.1 hay.1).mp heq4a
      have hqc := (h_quad_eq_iff cd.1 cd.2 hcx.1 hcy.1).mp heq4c
      have hy_a : ab.2 = ψ ab.1 ∨ ab.2 = φ (ψ ab.1) := by
        rcases hqa with h | h | h | h <;> [omega; exact Or.inl h; omega; exact Or.inr h]
      have hy_c : cd.2 = ψ cd.1 ∨ cd.2 = φ (ψ cd.1) := by
        rcases hqc with h | h | h | h <;> [omega; exact Or.inl h; omega; exact Or.inr h]
      have hb2_eq : ab.2 = min (ψ ab.1) (φ (ψ ab.1)) := by
        rcases hy_a with h | h
        · have hlt : ψ ab.1 < φ (ψ ab.1) := by rw [← h]; exact hay.2
          rw [min_eq_left (le_of_lt hlt), h]
        · have hlt : φ (ψ ab.1) < ψ ab.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem ab.1 hax.1), ← h]
            exact hay.2
          rw [min_eq_right (le_of_lt hlt), h]
      have hd2_eq : cd.2 = min (ψ cd.1) (φ (ψ cd.1)) := by
        rcases hy_c with h | h
        · have hlt : ψ cd.1 < φ (ψ cd.1) := by rw [← h]; exact hcy.2
          rw [min_eq_left (le_of_lt hlt), h]
        · have hlt : φ (ψ cd.1) < ψ cd.1 := by
            rw [← h]; conv_rhs => rw [← hφ_invol _ (hψ_mem cd.1 hcx.1), ← h]
            exact hcy.2
          rw [min_eq_right (le_of_lt hlt), h]
      exact Prod.ext heq (by rw [hb2_eq, hd2_eq, heq])
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hx
      rcases hx with ⟨⟨hx_reps, hx_lt⟩, hcross⟩
      let y := min (ψ x) (φ (ψ x))
      have hψ_ne : ψ x ≠ φ (ψ x) := (hφ_ne (ψ x) (hψ_mem x hx_reps.1)).symm
      have hy_mem : y ∈ Reps := by
        dsimp only [y]
        rw [Finset.mem_filter]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt)]; exact ⟨hψ_mem x hx_reps.1, hlt⟩
        · rw [min_eq_right (le_of_lt hlt)]
          exact ⟨hφ_mem _ (hψ_mem x hx_reps.1), by rw [hφ_invol _ (hψ_mem x hx_reps.1)]; exact hlt⟩
      have hφy_eq : φ y = max (ψ x) (φ (ψ x)) := by
        dsimp only [y]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hφ_invol _ (hψ_mem x hx_reps.1)]
      have hxy_lt : x < y := lt_min hx_lt.1 hx_lt.2
      have heq4 : R (x ^ 4) p = R (y ^ 4) p := by
        rw [h_quad_eq_iff x y hx_reps.1 ((Finset.mem_filter.mp hy_mem).1)]
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · right; left; dsimp only [y]; rw [min_eq_left (le_of_lt hlt)]
        · right; right; right; dsimp only [y]; rw [min_eq_right (le_of_lt hlt)]
      refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨Finset.mem_filter.mpr hx_reps, hy_mem⟩, hxy_lt⟩, heq4, by rw [← hφy_eq] at hcross; exact hcross⟩
  have hcross_total := crossings_mod_two hp_prime hp1 ha_cop ha_sq
  dsimp only at hcross_total
  have hm_k : m * (m - 1) / 2 % 2 = k % 2 := by
    have hm_eq : m = 2 * k := by omega
    rw [hm_eq]
    have hprod : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hprod, Nat.mul_mod, show (2 * k - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  have hr_mod : r p % 2 = (k + QuadReps_cross.card) % 2 := by
    have hCross_def : ({xy ∈ Rpairs | xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
        ({xy ∈ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} ×ˢ {i ∈ Icc 1 ((p - 1) / 2) | i < R (a * i) p} |
          xy.1 < xy.2 ∧ xy.2 < R (a * xy.1) p ∧ R (a * xy.1) p < R (a * xy.2) p}) := by
      ext xy; simp only [Rpairs, Reps, Finset.mem_filter, Finset.mem_product, and_assoc]; rfl
    have hInv_def : ({xy ∈ {xy ∈ {i ∈ Icc 1 h | i < φ i} ×ˢ {i ∈ Icc 1 h | i < φ i} | xy.1 < xy.2} |
          R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) =
        ({xy ∈ Rpairs | R (xy.1 ^ 4) p ≠ R (xy.2 ^ 4) p ∧ xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2}) := by
      ext xy; simp only [Rpairs, Reps, Finset.mem_filter]
    have hm_eq_nat : (p - 1) / 4 = m := rfl
    have hcross_mod_k : (Rpairs.filter (fun xy => xy.2 < φ xy.1 ∧ φ xy.1 < φ xy.2)).card % 2 = k % 2 := by
      rw [hCross_def, hcross_total, hm_eq_nat]
      exact hm_k
    rw [hInv_def] at h_inv_r
    rw [h_quad_cross_eq] at h_cross_split
    rw [r_eq_invCount, h_inv_r]
    exact mod_two_of_add_eq h_cross_split hcross_mod_k
  -- Step 4: Bijection of QuadReps x Fin 4 onto Icc 1 h (and QuadReps.card = k)
  let s₁ : Finset (ℕ × Fin 4) := QuadReps ×ˢ (Finset.univ : Finset (Fin 4))
  have h_quad_bij : ∀ (g_pow : ℕ → ZMod p) (c₀ : ZMod p) (hc₀ : c₀ ≠ 0),
      (∀ r : Fin 4, g_pow r.val = c₀ * b₀ ^ r.val ∨ g_pow r.val = c₀ * (-b₀) ^ r.val) →
      s₁.card = h ∧
      ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.BijOn f_map (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
    intro g_pow c₀ hc₀ hg_pow
    have hmaps : ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.MapsTo f_map (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
      intro f_map hf_map ⟨x, r⟩ hxr
      rw [Finset.mem_coe] at hxr ⊢
      have hxr' : x ∈ QuadReps := (Finset.mem_product.mp hxr).1
      rw [Finset.mem_filter, Finset.mem_filter] at hxr'
      have hx_mem := hxr'.1.1
      have hx0 : (x : ZMod p) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx_mem).1; have := (mem_Icc.mp hx_mem).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
      have hg_ne0 : g_pow r.val ≠ 0 := by
        rcases hg_pow r with h | h <;> rw [h]
        · exact mul_ne_zero hc₀ (pow_ne_zero _ hb0_ne0)
        · exact mul_ne_zero hc₀ (pow_ne_zero _ (neg_ne_zero.mpr hb0_ne0))
      have hdvd : ¬ p ∣ ((x : ZMod p) * g_pow r.val).val := by
        intro hd
        rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd
        exact mul_ne_zero hx0 hg_ne0 hd
      rw [hf_map (x, r)]
      exact R_mem_Icc hp_odd hp0 hdvd
    have hinj : ∀ f_map : ℕ × Fin 4 → ℕ,
        (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
        Set.InjOn f_map (s₁ : Set (ℕ × Fin 4)) := by
      intro f_map hf_map ⟨x₁, r₁⟩ h1 ⟨x₂, r₂⟩ h2 heq
      rw [Finset.mem_coe] at h1 h2
      have hx1_q := (Finset.mem_product.mp h1).1
      have hx2_q := (Finset.mem_product.mp h2).1
      rw [Finset.mem_filter, Finset.mem_filter] at hx1_q hx2_q
      have hx1_mem := hx1_q.1.1; have hx2_mem := hx2_q.1.1
      rw [hf_map (x₁, r₁), hf_map (x₂, r₂), R_eq_iff_zmod hp0 hp_odd] at heq
      simp only [ZMod.natCast_zmod_val] at heq
      have hg_sign : ∀ r : Fin 4, g_pow r.val = c₀ * b₀ ^ r.val ∨ g_pow r.val = -(c₀ * b₀ ^ r.val) := by
        intro r
        rcases hg_pow r with h | h
        · exact Or.inl h
        · rw [h, neg_pow]
          rcases Nat.mod_two_eq_zero_or_one r.val with hm | hm
          · left; rw [neg_one_pow_eq_pow_mod_two, hm, pow_zero, one_mul]
          · right; rw [neg_one_pow_eq_pow_mod_two, hm, pow_one]; ring
      have hc₀_or : (x₁ : ZMod p) * b₀ ^ r₁.val = (x₂ : ZMod p) * b₀ ^ r₂.val ∨
          (x₁ : ZMod p) * b₀ ^ r₁.val = -((x₂ : ZMod p) * b₀ ^ r₂.val) := by
        rcases hg_sign r₁ with hg1 | hg1 <;> rcases hg_sign r₂ with hg2 | hg2 <;>
        rw [hg1, hg2] at heq <;> rcases heq with heq | heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · left; apply mul_left_cancel₀ hc₀; linear_combination -heq
        · right; apply mul_left_cancel₀ hc₀; linear_combination -heq
      have h4_eq : R (x₁ ^ 4) p = R (x₂ ^ 4) p := by
        rw [R_eq_iff_zmod hp0 hp_odd]
        have hpow4 : ((x₁ : ZMod p) * b₀ ^ r₁.val) ^ 4 = ((x₂ : ZMod p) * b₀ ^ r₂.val) ^ 4 := by
          rcases hc₀_or with h | h
          · rw [h]
          · rw [h, neg_pow, show (-1 : ZMod p) ^ 4 = 1 by ring, one_mul]
        simp only [mul_pow, ← pow_mul] at hpow4
        rw [show r₁.val * 4 = 4 * r₁.val by ring, show r₂.val * 4 = 4 * r₂.val by ring,
          pow_mul, pow_mul, hb0_4] at hpow4
        push_cast
        have hneg1_sq : ∀ n : ℕ, (-1 : ZMod p) ^ n = if n % 2 = 0 then 1 else -1 := by
          intro n; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [neg_one_pow_eq_pow_mod_two, h] <;> simp
        rw [hneg1_sq r₁.val, hneg1_sq r₂.val] at hpow4
        rcases Nat.mod_two_eq_zero_or_one r₁.val with hr1 | hr1 <;>
        rcases Nat.mod_two_eq_zero_or_one r₂.val with hr2 | hr2 <;>
        simp only [hr1, hr2, ↓reduceIte, one_ne_zero, mul_one, mul_neg_one] at hpow4
        · left; exact hpow4
        · right; exact hpow4
        · right; exact (neg_inj.mp (by rw [neg_neg]; exact hpow4.symm)).symm
        · left; exact neg_inj.mp hpow4
      have hx_eq : x₁ = x₂ := by
        dsimp only at hx1_q hx2_q
        have hq := (h_quad_eq_iff x₁ x₂ hx1_mem hx2_mem).mp h4_eq
        rcases hq with h | h | h | h
        · exact h.symm
        · exfalso
          have hφ2 : φ (ψ x₂) = x₁ := by rw [h, hψ_sq, hφ_invol x₁ hx1_mem]
          have := hx2_q.2.2; have := hx1_q.2.1; omega
        · exfalso
          have hφ2 : φ x₂ = x₁ := by rw [h, hφ_invol x₁ hx1_mem]
          have := hx2_q.1.2; have := hx1_q.1.2; omega
        · exfalso
          have hψ2 : ψ x₂ = x₁ := by rw [h, hψ_comm, hψ_sq, hφ_invol x₁ hx1_mem]
          have := hx2_q.2.1; have := hx1_q.2.2; omega
      subst hx_eq
      have hx1_0 : (x₁ : ZMod p) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := (mem_Icc.mp hx1_mem).1; have := (mem_Icc.mp hx1_mem).2
        exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
      have hb_or : b₀ ^ r₁.val = b₀ ^ r₂.val ∨ b₀ ^ r₁.val = -(b₀ ^ r₂.val) := by
        rcases hc₀_or with h | h
        · left; exact mul_left_cancel₀ hx1_0 h
        · right; apply mul_left_cancel₀ hx1_0; linear_combination h
      have hr_eq : r₁ = r₂ := by
        rcases lt_trichotomy r₁.val r₂.val with hlt | heqr | hgt
        · exfalso
          have hpow : b₀ ^ r₁.val * 1 = b₀ ^ r₁.val * b₀ ^ (r₂.val - r₁.val) ∨
              b₀ ^ r₁.val * 1 = b₀ ^ r₁.val * (-(b₀ ^ (r₂.val - r₁.val))) := by
            rcases hb_or with h | h
            · left; rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h
            · right; rw [mul_one, mul_neg, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact h
          have hd_ne := hb0_pows_ne (r₂.val - r₁.val) (by omega) (by omega)
          rcases hpow with h | h
          · exact hd_ne.1 (mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h).symm
          · apply hd_ne.2
            have hneg1 : 1 = -(b₀ ^ (r₂.val - r₁.val)) := mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h
            rw [← neg_inj, neg_neg]; exact hneg1.symm
        · exact Fin.ext heqr
        · exfalso
          have hpow : b₀ ^ r₂.val * 1 = b₀ ^ r₂.val * b₀ ^ (r₁.val - r₂.val) ∨
              b₀ ^ r₂.val * 1 = b₀ ^ r₂.val * (-(b₀ ^ (r₁.val - r₂.val))) := by
            rcases hb_or with h | h
            · left; rw [mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact h.symm
            · right; rw [mul_one, mul_neg, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
              calc b₀ ^ r₂.val = -(-b₀ ^ r₂.val) := (neg_neg _).symm
                _ = -(b₀ ^ r₁.val) := by rw [← h]
          have hd_ne := hb0_pows_ne (r₁.val - r₂.val) (by omega) (by omega)
          rcases hpow with h | h
          · exact hd_ne.1 (mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h).symm
          · apply hd_ne.2
            have hneg1 : 1 = -(b₀ ^ (r₁.val - r₂.val)) := mul_left_cancel₀ (pow_ne_zero _ hb0_ne0) h
            rw [← neg_inj, neg_neg]; exact hneg1.symm
      exact Prod.ext rfl hr_eq
    let f₀ : ℕ × Fin 4 → ℕ := fun xr => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p
    have hf₀_surj : Set.SurjOn f₀ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) := by
      intro y hy
      have hrep_of : ∀ z ∈ Icc 1 h, ∃ w ∈ Reps, w = z ∨ w = φ z := by
        intro z hz
        by_cases hlt : z < φ z
        · exact ⟨z, Finset.mem_filter.mpr ⟨hz, hlt⟩, Or.inl rfl⟩
        · have hz_ne := (hφ_ne z hz).symm
          exact ⟨φ z, Finset.mem_filter.mpr ⟨hφ_mem z hz, by rw [hφ_invol z hz]; omega⟩, Or.inr rfl⟩
      obtain ⟨x₀, hx₀_reps, hx₀_or⟩ := hrep_of y hy
      have hx₀_mem : x₀ ∈ Icc 1 h := (Finset.mem_filter.mp hx₀_reps).1
      have hx₀_lt : x₀ < φ x₀ := (Finset.mem_filter.mp hx₀_reps).2
      obtain ⟨x₁, hx₁_reps, hx₁_or⟩ := hrep_of (ψ x₀) (hψ_mem x₀ hx₀_mem)
      have hx₁_mem : x₁ ∈ Icc 1 h := (Finset.mem_filter.mp hx₁_reps).1
      have hx₁_lt : x₁ < φ x₁ := (Finset.mem_filter.mp hx₁_reps).2
      have hψx0_mem : ψ x₀ ∈ Icc 1 h := hψ_mem x₀ hx₀_mem
      have hx1_ne_x0 : x₁ ≠ x₀ := by
        intro heq
        have hx0_0 : (x₀ : ZMod p) ≠ 0 := by
          intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
          have := (mem_Icc.mp hx₀_mem).1; have := (mem_Icc.mp hx₀_mem).2
          exact absurd (Nat.eq_zero_of_dvd_of_lt h0 (by omega)) (by omega)
        have hor : x₀ = ψ x₀ ∨ x₀ = φ (ψ x₀) := by
          rcases hx₁_or with h | h
          · rw [heq] at h; exact Or.inl h
          · rw [heq] at h; exact Or.inr h
        rcases hor with h | h
        · have hR : R (b * x₀) p = R x₀ p := by
            have hψ' : ψ x₀ = x₀ := h.symm
            change R (b * x₀) p = x₀ at hψ'
            rw [hψ', R_eq_self (by have := (mem_Icc.mp hx₀_mem).2; omega) hp_odd]
          rcases (R_eq_iff_zmod hp0 hp_odd).mp hR with hz | hz
          · apply (hb0_pows_ne 1 (by omega) (by omega)).1
            rw [pow_one]; apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
          · apply (hb0_pows_ne 1 (by omega) (by omega)).2
            rw [pow_one]; apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
        · have hR : R (b ^ 3 * x₀) p = R x₀ p := by
            rw [← hψ_3, ← h, R_eq_self (by have := (mem_Icc.mp hx₀_mem).2; omega) hp_odd]
          rcases (R_eq_iff_zmod hp0 hp_odd).mp hR with hz | hz
          · apply (hb0_pows_ne 3 (by omega) (by omega)).1
            apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
          · apply (hb0_pows_ne 3 (by omega) (by omega)).2
            apply mul_right_cancel₀ hx0_0; push_cast at hz; linear_combination hz
      let x := min x₀ x₁
      have hx_quad : x ∈ QuadReps := by
        rw [Finset.mem_filter]
        rcases lt_or_gt_of_ne hx1_ne_x0.symm with hlt | hlt
        · have hx_eq : x = x₀ := min_eq_left (le_of_lt hlt)
          rw [hx_eq]
          refine ⟨hx₀_reps, ?_⟩
          rcases hx₁_or with h | h
          · exact ⟨by rw [← h]; exact hlt, lt_trans hlt (by rw [← h]; exact hx₁_lt)⟩
          · have hψ_eq : ψ x₀ = φ x₁ := by rw [h, hφ_invol _ hψx0_mem]
            exact ⟨lt_trans hlt (by rw [← hψ_eq] at hx₁_lt; exact hx₁_lt), by rw [← h]; exact hlt⟩
        · have hx_eq : x = x₁ := min_eq_right (le_of_lt hlt)
          rw [hx_eq]
          refine ⟨hx₁_reps, ?_⟩
          have hpair : (ψ x₁ = x₀ ∧ φ (ψ x₁) = φ x₀) ∨ (ψ x₁ = φ x₀ ∧ φ (ψ x₁) = x₀) := by
            rcases hx₁_or with h | h
            · right; rw [h, hψ_sq, hφ_invol x₀ hx₀_mem]; exact ⟨rfl, rfl⟩
            · left; rw [h, hψ_comm, hψ_sq, hφ_invol x₀ hx₀_mem]; exact ⟨rfl, rfl⟩
          rcases hpair with ⟨hp1', hp2'⟩ | ⟨hp1', hp2'⟩
          · exact ⟨by rw [hp1']; exact hlt, by rw [hp2']; exact lt_trans hlt hx₀_lt⟩
          · exact ⟨by rw [hp1']; exact lt_trans hlt hx₀_lt, by rw [hp2']; exact hlt⟩
      have hx_mem : x ∈ Icc 1 h := (Finset.mem_filter.mp (Finset.mem_filter.mp hx_quad).1).1
      have h4_yx : R (x ^ 4) p = R (y ^ 4) p := by
        have h4_x0_y : R (x₀ ^ 4) p = R (y ^ 4) p := by
          rcases hx₀_or with h | h <;> rw [h]
          exact hf_inv y hy
        have h4_x1_x0 : R (x₁ ^ 4) p = R (x₀ ^ 4) p := by
          rcases hx₁_or with h | h
          · rw [h, hf_psi]
          · rw [h, hf_inv _ hψx0_mem, hf_psi]
        rcases le_total x₀ x₁ with hle | hle
        · dsimp only [x]; rw [min_eq_left hle]; exact h4_x0_y
        · dsimp only [x]; rw [min_eq_right hle]; exact h4_x1_x0.trans h4_x0_y
      have hq := (h_quad_eq_iff x y hx_mem hy).mp h4_yx
      have hr_pow : ∀ r : ℕ, R ((x : ZMod p) * b₀ ^ r).val p = R (b ^ r * x) p := by
        intro r
        rw [R_eq_iff_zmod hp0 hp_odd]
        left; push_cast; rw [ZMod.natCast_zmod_val]; change (x : ZMod p) * b₀ ^ r = b₀ ^ r * x; ring
      have hr_set : ∃ r : Fin 4, f₀ (x, r) = y := by
        have hy_R : R y p = y := R_eq_self (by have := (mem_Icc.mp hy).2; omega) hp_odd
        rcases hq with rfl | rfl | rfl | rfl
        · refine ⟨0, ?_⟩
          dsimp only [f₀]; rw [show (0 : Fin 4).val = 0 from rfl, hr_pow 0, pow_zero, one_mul, hy_R]
        · refine ⟨1, ?_⟩
          dsimp only [f₀]; rw [show (1 : Fin 4).val = 1 from rfl, hr_pow 1, pow_one]
        · refine ⟨2, ?_⟩
          dsimp only [f₀]; rw [show (2 : Fin 4).val = 2 from rfl, hr_pow 2, hφ_eq_b2]
        · refine ⟨3, ?_⟩
          dsimp only [f₀]; rw [show (3 : Fin 4).val = 3 from rfl, hr_pow 3, hψ_3]
      obtain ⟨r, hr⟩ := hr_set
      exact ⟨(x, r), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx_quad, Finset.mem_univ r⟩), hr⟩
    have hcard_ge : h ≤ s₁.card := by
      have hsub : Icc 1 h ⊆ s₁.image f₀ := by
        intro y hy
        obtain ⟨xr, hxr, rfl⟩ := hf₀_surj hy
        exact Finset.mem_image_of_mem f₀ hxr
      calc h = (Icc 1 h).card := by rw [Nat.card_Icc]; omega
        _ ≤ (s₁.image f₀).card := Finset.card_le_card hsub
        _ ≤ s₁.card := Finset.card_image_le
    have hcard_eq : s₁.card = h := by
      have h1 : ∀ f_map : ℕ × Fin 4 → ℕ,
          (∀ xr, f_map xr = R ((xr.1 : ZMod p) * g_pow xr.2.val).val p) →
          s₁.card ≤ h := by
        intro f_map hf_map
        calc s₁.card
            ≤ (Icc 1 h).card := Finset.card_le_card_of_injOn f_map (hmaps f_map hf_map) (hinj f_map hf_map)
          _ = h := by rw [Nat.card_Icc]; omega
      exact le_antisymm (h1 _ (fun _ => rfl)) hcard_ge
    refine ⟨hcard_eq, ?_⟩
    intro f_map hf_map
    have h_img_eq : s₁.image f_map = Icc 1 h := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨xr, hxr, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps f_map hf_map hxr
      · rw [Finset.card_image_of_injOn (hinj f_map hf_map), hcard_eq, Nat.card_Icc]; omega
    refine ⟨hmaps f_map hf_map, hinj f_map hf_map, ?_⟩
    intro y hy
    rw [← h_img_eq, Finset.coe_image] at hy
    exact hy
  -- Step 5: Real cosine product & Complex cyclotomic factorization
  have h_b0_sub_ne : b₀ - 1 ≠ 0 := fun h0 => (hb0_pows_ne 1 (by omega) (by omega)).1 (by rw [pow_one]; exact sub_eq_zero.mp h0)
  have h_b0_add_ne : b₀ + 1 ≠ 0 := fun h0 => (hb0_pows_ne 1 (by omega) (by omega)).2 (by rw [pow_one]; exact add_eq_zero_iff_eq_neg.mp h0)
  let f₁ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ - 1) * (-b₀) ^ xr.2.val
  let f₂ : ℕ × Fin 4 → ZMod p := fun xr => (xr.1 : ZMod p) * (b₀ + 1) * b₀ ^ xr.2.val
  let r₁ : ℕ × Fin 4 → ℕ := fun xr => R (f₁ xr).val p
  let r₂ : ℕ × Fin 4 → ℕ := fun xr => R (f₂ xr).val p
  have hr₀_spec := h_quad_bij (fun r => b₀ ^ r) 1 one_ne_zero (fun r => Or.inl (by ring))
  have hr₁_spec := h_quad_bij (fun r => (b₀ - 1) * (-b₀) ^ r) (b₀ - 1) h_b0_sub_ne (fun r => Or.inr rfl)
  have hr₂_spec := h_quad_bij (fun r => (b₀ + 1) * b₀ ^ r) (b₀ + 1) h_b0_add_ne (fun r => Or.inl rfl)
  have hs₁_card : s₁.card = h := hr₁_spec.1
  have hQuad_card : QuadReps.card = k := by
    have h4 : s₁.card = QuadReps.card * 4 := by
      dsimp only [s₁]; rw [Finset.card_product, Finset.card_fin]
    omega
  have hr₀_bij : Set.BijOn (fun xr : ℕ × Fin 4 => R ((xr.1 : ZMod p) * b₀ ^ xr.2.val).val p)
      (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₀_spec.2 _ (fun _ => rfl)
  have hr₁_bij : Set.BijOn r₁ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₁_spec.2 r₁ (fun xr => by dsimp only [r₁, f₁]; rw [mul_assoc])
  have hr₂_bij : Set.BijOn r₂ (s₁ : Set (ℕ × Fin 4)) (Icc 1 h) :=
    hr₂_spec.2 r₂ (fun xr => by dsimp only [r₂, f₂]; rw [mul_assoc])
  let Δ : ℕ → ℝ := fun x =>
    (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
    (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p))
  have hcos_ord : ∀ u v, u ∈ Icc 1 h → v ∈ Icc 1 h →
      (u < v → Real.cos (2 * Real.pi * (v : ℝ) / p) < Real.cos (2 * Real.pi * (u : ℝ) / p)) ∧
      (v < u → Real.cos (2 * Real.pi * (u : ℝ) / p) < Real.cos (2 * Real.pi * (v : ℝ) / p)) := by
    intro u v hu hv
    have hu_mem : 2 * Real.pi * (u : ℝ) / p ∈ Set.Icc 0 Real.pi := by
      have hu1 := (mem_Icc.mp hu).1; have hu2 := (mem_Icc.mp hu).2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
        have : (2 : ℝ) * u ≤ p := by exact_mod_cast (show 2 * u ≤ p by omega)
        nlinarith only [Real.pi_pos, this]
    have hv_mem : 2 * Real.pi * (v : ℝ) / p ∈ Set.Icc 0 Real.pi := by
      have hv1 := (mem_Icc.mp hv).1; have hv2 := (mem_Icc.mp hv).2
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
        have : (2 : ℝ) * v ≤ p := by exact_mod_cast (show 2 * v ≤ p by omega)
        nlinarith only [Real.pi_pos, this]
    constructor <;> intro hlt
    · apply Real.strictAntiOn_cos hu_mem hv_mem
      have : (u : ℝ) < (v : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this (by positivity)) (by positivity)
    · apply Real.strictAntiOn_cos hv_mem hu_mem
      have : (v : ℝ) < (u : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this (by positivity)) (by positivity)
  have hΔ_sign : ∀ x ∈ QuadReps,
      (x ∈ QuadReps_cross → 16 * Δ x < 0) ∧ (x ∉ QuadReps_cross → 0 < 16 * Δ x) := by
    intro x hx
    have hx_reps := (Finset.mem_filter.mp hx).1
    have hx_mem := (Finset.mem_filter.mp hx_reps).1
    have hx_lt := (Finset.mem_filter.mp hx).2
    have hψ_mem' := hψ_mem x hx_mem
    have hφψ_mem' := hφ_mem _ hψ_mem'
    have hφx_mem' := hφ_mem x hx_mem
    have h1 : 0 < Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) :=
      sub_pos.mpr ((hcos_ord x (ψ x) hx_mem hψ_mem').1 hx_lt.1)
    have h2 : 0 < Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) :=
      sub_pos.mpr ((hcos_ord x (φ (ψ x)) hx_mem hφψ_mem').1 hx_lt.2)
    have hφx_ne1 : φ x ≠ ψ x := by
      intro heq
      have := congrArg φ heq
      rw [hφ_invol x hx_mem] at this
      omega
    have hφx_ne2 : φ x ≠ φ (ψ x) := by
      intro heq
      have := congrArg φ heq
      rw [hφ_invol x hx_mem, hφ_invol _ hψ_mem'] at this
      omega
    have hψ_ne : ψ x ≠ φ (ψ x) := (hφ_ne _ hψ_mem').symm
    constructor
    · intro hcross
      have hc := (Finset.mem_filter.mp hcross).2
      have h34_neg :
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) < 0 := by
        rcases lt_or_gt_of_ne hψ_ne with hlt | hlt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hc
          have ha : Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) < 0 :=
            sub_neg.mpr ((hcos_ord (ψ x) (φ x) hψ_mem' hφx_mem').1 hc.1)
          have hb : 0 < Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) :=
            sub_pos.mpr ((hcos_ord (φ x) (φ (ψ x)) hφx_mem' hφψ_mem').1 hc.2)
          exact mul_neg_of_neg_of_pos ha hb
        · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hc
          have ha : 0 < Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p) :=
            sub_pos.mpr ((hcos_ord (φ x) (ψ x) hφx_mem' hψ_mem').1 hc.2)
          have hb : Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p) < 0 :=
            sub_neg.mpr ((hcos_ord (φ (ψ x)) (φ x) hφψ_mem' hφx_mem').1 hc.1)
          exact mul_neg_of_pos_of_neg ha hb
      have hpos12 : 0 < (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) :=
        mul_pos h1 h2
      have hΔ_neg : Δ x < 0 := by
        dsimp only [Δ]; rw [mul_assoc]; exact mul_neg_of_pos_of_neg hpos12 h34_neg
      exact mul_neg_of_pos_of_neg (by norm_num) hΔ_neg
    · intro hncross
      have hnc : ¬ (min (ψ x) (φ (ψ x)) < φ x ∧ φ x < max (ψ x) (φ (ψ x))) := by
        intro hc; exact hncross (Finset.mem_filter.mpr ⟨hx, hc⟩)
      have h34_pos :
          0 < (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (ψ x : ℝ) / p)) *
          (Real.cos (2 * Real.pi * (φ x : ℝ) / p) - Real.cos (2 * Real.pi * (φ (ψ x) : ℝ) / p)) := by
        rcases lt_or_gt_of_ne hφx_ne1 with hlt1 | hlt1 <;> rcases lt_or_gt_of_ne hφx_ne2 with hlt2 | hlt2
        · exact mul_pos (sub_pos.mpr ((hcos_ord (φ x) (ψ x) hφx_mem' hψ_mem').1 hlt1))
            (sub_pos.mpr ((hcos_ord (φ x) (φ (ψ x)) hφx_mem' hφψ_mem').1 hlt2))
        · exfalso; apply hnc; exact ⟨lt_of_eq_of_lt (min_eq_right (le_of_lt (lt_trans hlt2 hlt1))) hlt2,
            lt_of_lt_of_eq hlt1 (max_eq_left (le_of_lt (lt_trans hlt2 hlt1))).symm⟩
        · exfalso; apply hnc; exact ⟨lt_of_eq_of_lt (min_eq_left (le_of_lt (lt_trans hlt1 hlt2))) hlt1,
            lt_of_lt_of_eq hlt2 (max_eq_right (le_of_lt (lt_trans hlt1 hlt2))).symm⟩
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hcos_ord (ψ x) (φ x) hψ_mem' hφx_mem').1 hlt1))
            (sub_neg.mpr ((hcos_ord (φ (ψ x)) (φ x) hφψ_mem' hφx_mem').1 hlt2))
      have hΔ_pos : 0 < Δ x := by
        dsimp only [Δ]; rw [mul_assoc]; exact mul_pos (mul_pos h1 h2) h34_pos
      exact mul_pos (by norm_num) hΔ_pos
  let P_real : ℝ := ∏ x ∈ QuadReps, (16 * Δ x)
  have hP_neg_iff : P_real < 0 ↔ QuadReps_cross.card % 2 = 1 := by
    have hsplit : P_real = (∏ x ∈ QuadReps.filter (fun x => x ∈ QuadReps_cross), (16 * Δ x)) *
        (∏ x ∈ QuadReps.filter (fun x => x ∉ QuadReps_cross), (16 * Δ x)) := by
      dsimp only [P_real]
      exact (Finset.prod_filter_mul_prod_filter_not QuadReps (fun x => x ∈ QuadReps_cross) (fun x => 16 * Δ x)).symm
    have hfilt_eq : QuadReps.filter (fun x => x ∈ QuadReps_cross) = QuadReps_cross := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨_, hx⟩; exact hx
      · intro hx; exact ⟨(Finset.mem_filter.mp hx).1, hx⟩
    have hpos_rest : 0 < ∏ x ∈ QuadReps.filter (fun x => x ∉ QuadReps_cross), (16 * Δ x) := by
      apply Finset.prod_pos
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (hΔ_sign x hx.1).2 hx.2
    have hneg_prod : (∏ x ∈ QuadReps_cross, (16 * Δ x)) =
        (-1 : ℝ) ^ QuadReps_cross.card * ∏ x ∈ QuadReps_cross, (-(16 * Δ x)) := by
      have h1 : (∏ x ∈ QuadReps_cross, (-(16 * Δ x))) = ∏ x ∈ QuadReps_cross, ((-1 : ℝ) * (16 * Δ x)) := by
        apply Finset.prod_congr rfl; intro x _; ring
      rw [h1]
      conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by ring, one_pow, one_mul]
    have hpos_neg : 0 < ∏ x ∈ QuadReps_cross, (-(16 * Δ x)) := by
      apply Finset.prod_pos
      intro x hx
      exact neg_pos.mpr ((hΔ_sign x (Finset.mem_filter.mp hx).1).1 hx)
    rw [hsplit, hfilt_eq, hneg_prod, mul_assoc]
    exact neg_one_pow_mul_neg_iff (mul_pos hpos_neg hpos_rest)
  have hQuad_cross_N := mod8_complex_sign hp_prime hp8 hb0_4 QuadReps QuadReps_cross
    φ ψ (fun _ => rfl) hφ_eq_b2 hψ_3 Δ (fun _ => rfl) hP_neg_iff hr₁_bij hr₂_bij
  have hr_N : r p % 2 = ((p - 1) / 8 +
      (((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) - 1) * (-(b : ZMod p)) ^ xr.2.val).val)).card +
       ((QuadReps ×ˢ (Finset.univ : Finset (Fin 4))).filter (fun xr =>
        (p - 1) / 2 < ((xr.1 : ZMod p) * ((b : ZMod p) + 1) * (b : ZMod p) ^ xr.2.val).val)).card)) % 2 := by
    rw [hr_mod, Nat.add_mod, hQuad_cross_N, ← Nat.add_mod]
  exact mod8_zmod_legendre hp_prime hp8 hb0_4 QuadReps hQuad_card hr₀_bij hr₁_bij hr₂_bij hr_N

theorem case_mod8_eq_1 {p : ℕ} (hp_prime : p.Prime) (hp8 : p % 8 = 1) :
    r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : p % 2 = 1 := by omega
  have hp0 : 0 < p := hp_prime.pos
  have hp17 : 17 ≤ p := by
    have h2 : 2 ≤ p := hp_prime.two_le
    have h9 : p ≠ 9 := by
      intro h9; rw [h9] at hp_prime; norm_num at hp_prime
    omega
  set k := (p - 1) / 8
  have hk0 : 0 < k := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = 8 * k := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  set b_u : (ZMod p)ˣ := g ^ k
  have hord_bu : orderOf b_u = 8 := by
    rw [orderOf_pow, hord_g, Nat.gcd_eq_right (dvd_mul_left k 8), Nat.mul_div_cancel _ hk0]
  have hbu8 : b_u ^ 8 = 1 := by rw [← hord_bu]; exact pow_orderOf_eq_one b_u
  have hbu4_ne1 : b_u ^ 4 ≠ 1 := by
    intro h4; have hd := orderOf_dvd_of_pow_eq_one h4; rw [hord_bu] at hd; omega
  have hbu4_val : (b_u : ZMod p) ^ 4 = -1 := by
    have hsq : ((b_u : ZMod p) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, hbu8, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exfalso; apply hbu4_ne1; ext; push_cast; exact h1
    · exact h1
  have hbu_dvd : ¬ p ∣ (b_u : ZMod p).val := by
    intro hd; rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd; exact b_u.ne_zero hd
  let b : ℕ := R (b_u : ZMod p).val p
  have hb1 : 1 ≤ b := R_pos hbu_dvd hp0
  have hb2 : b ≤ (p - 1) / 2 := R_le_half hp_odd hp0
  have hb_cop : Nat.Coprime b p :=
    Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hb0_4 : (b : ZMod p) ^ 4 = -1 := by
    have hRb := R_zmod_eq (k := (b_u : ZMod p).val) hp0
    simp only [ZMod.natCast_zmod_val] at hRb
    rcases hRb with h1 | h1 <;> rw [h1]
    · exact hbu4_val
    · rw [neg_pow, show (-1 : ZMod p) ^ 4 = 1 by ring, one_mul]; exact hbu4_val
  let a : ℕ := R (b ^ 2) p
  have ha_dvd : ¬ p ∣ b ^ 2 := by
    intro hd; have hpb : p ∣ b := hp_prime.dvd_of_dvd_pow hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hpb (by omega)) (by omega)
  have ha1 : 1 ≤ a := R_pos ha_dvd hp0
  have ha2 : a ≤ (p - 1) / 2 := R_le_half hp_odd hp0
  have ha_cop : Nat.Coprime a p :=
    Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have ha_sq : (a : ZMod p) ^ 2 = -1 := by
    have hRa := R_zmod_eq (k := b ^ 2) hp0
    push_cast at hRa
    rcases hRa with h1 | h1 <;> rw [h1]
    · rw [← pow_mul]; exact hb0_4
    · rw [neg_sq, ← pow_mul]; exact hb0_4
  exact case_mod8_eq_1_with_ba hp_prime hp8 hb1 hb2 hb_cop hb0_4 rfl ha1 ha2 ha_cop ha_sq

end A319894Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a319894.main := by
  intro p hp_prime hp_ne2
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp_ne2
    · exact hodd
  refine ⟨?_, ?_, ?_⟩
  · exact A319894Proof.case_mod4_eq_3 hp_prime
  · exact A319894Proof.case_mod8_eq_5 hp_prime
  · exact A319894Proof.case_mod8_eq_1 hp_prime

