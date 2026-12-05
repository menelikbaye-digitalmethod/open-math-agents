import OMAStatements.S_oeis_a140608

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a140608

namespace OEISA140608Proof

private lemma three_dvd_two_pow_two_mul_sub_one (k : ℕ) : 3 ∣ 2 ^ (2 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * (k + 1)) - 1 = 4 * (2 ^ (2 * k) - 1) + 3 := by
      have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, pow_add]
        ring
      omega
    rw [h2]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)

private lemma card_filter_mod_three_ne_zero (k : ℕ) :
    ((Finset.range (3 * k)).filter (fun x => x % 3 ≠ 0)).card = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [h1]
    simp only [Finset.range_add_one, Finset.filter_insert]
    have hm0 : ¬ (3 * k) % 3 ≠ 0 := by omega
    have hm1 : (3 * k + 1) % 3 ≠ 0 := by omega
    have hm2 : (3 * k + 2) % 3 ≠ 0 := by omega
    rw [if_pos hm2, if_pos hm1, if_neg hm0]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · omega
    · simp
    · simp

private lemma three_mul_totient_le {m : ℕ} (h3 : 3 ∣ m) : 3 * m.totient ≤ 2 * m := by
  rcases h3 with ⟨k, rfl⟩
  have hsub : (Finset.range (3 * k)).filter (3 * k).Coprime ⊆
      (Finset.range (3 * k)).filter (fun x => x % 3 ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, ?_⟩
    intro hmod
    have h3x : 3 ∣ x := Nat.dvd_of_mod_eq_zero hmod
    have h3g : 3 ∣ Nat.gcd (3 * k) x := Nat.dvd_gcd (dvd_mul_right 3 k) h3x
    rw [hx.2] at h3g
    omega
  have hle := Finset.card_le_card hsub
  rw [card_filter_mod_three_ne_zero] at hle
  change (Finset.filter (3 * k).Coprime (Finset.range (3 * k))).card ≤ 2 * k at hle
  have htot : (3 * k).totient = ((Finset.range (3 * k)).filter (3 * k).Coprime).card :=
    Nat.totient_eq_card_coprime (3 * k)
  omega

private lemma growth_bound {p : ℕ} (hp : 5 ≤ p) : 6 * p * 2 ^ p + 4 < 2 ^ (2 * p) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [Nat.mul_add, pow_add]; ring
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]; ring
    rw [hpow1, hpow2]
    have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith

private lemma orderOf_two_mod {p : ℕ} (hp : 5 ≤ p) :
    orderOf (2 : ZMod (2 ^ (2 * p) - 1)) = 2 * p := by
  set m := 2 ^ (2 * p) - 1 with hm_def
  have hpow_ge : 2 ^ (2 * p) ≥ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_gt1 : 1 < m := by omega
  have hm_add : m + 1 = 2 ^ (2 * p) := by omega
  rw [orderOf_eq_iff (by omega : 0 < 2 * p)]
  constructor
  · have hcast : (2 : ZMod m) ^ (2 * p) = ((2 ^ (2 * p) : ℕ) : ZMod m) := by norm_cast
    rw [hcast, ← hm_add, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · intro j hjlt hjpos heq
    have hcast : ((2 ^ j : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      simpa using heq
    have hmodeq : 2 ^ j ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hjle : j ≤ 2 * p - 1 := by omega
    have h2j_le : 2 ^ j ≤ 2 ^ (2 * p - 1) := Nat.pow_le_pow_right (by norm_num) hjle
    have hhalf : 2 * 2 ^ (2 * p - 1) = 2 ^ (2 * p) := by
      conv_rhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ]
      ring
    have h2j_lt_m : 2 ^ j < m := by omega
    have hmod_l : 2 ^ j % m = 2 ^ j := Nat.mod_eq_of_lt h2j_lt_m
    have hmod_r : 1 % m = 1 := Nat.mod_eq_of_lt hm_gt1
    change 2 ^ j % m = 1 % m at hmodeq
    rw [hmod_l, hmod_r] at hmodeq
    have h2j_ge2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma pow_period_mod {m a x : ℕ} (h : (2 ^ a * x) % m = x % m) :
    ∀ q r, (2 ^ (a * q + r) * x) % m = (2 ^ r * x) % m := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have hmul : 2 ^ (a * (q + 1) + r) * x = 2 ^ (a * q + r) * (2 ^ a * x) := by
      rw [show a * (q + 1) + r = (a * q + r) + a by ring, pow_add]
      ring
    rw [hmul, ← Nat.mul_mod_mod, h, Nat.mul_mod_mod, ih]

private lemma pow_gcd_mod {m x : ℕ} :
    ∀ a b, (2 ^ a * x) % m = x % m → (2 ^ b * x) % m = x % m →
      (2 ^ Nat.gcd a b * x) % m = x % m := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]
      apply ih (b % a) (Nat.mod_lt b hpos) a _ ha
      have hdiv := pow_period_mod ha (b / a) (b % a)
      rw [Nat.div_add_mod] at hdiv
      rw [← hdiv, hb]

private lemma two_pow_period (p x : ℕ) :
    (2 ^ (2 * p) * x) % (2 ^ (2 * p) - 1) = x % (2 ^ (2 * p) - 1) := by
  set m := 2 ^ (2 * p) - 1
  have hpow : 1 ≤ 2 ^ (2 * p) := Nat.one_le_two_pow
  have h1 : 2 ^ (2 * p) * x = m * x + x := by
    have : 2 ^ (2 * p) = m + 1 := by omega
    rw [this]; ring
  rw [h1, Nat.mul_add_mod]

private lemma two_pow_mod_period (p j x : ℕ) :
    (2 ^ (j % (2 * p)) * x) % (2 ^ (2 * p) - 1) = (2 ^ j * x) % (2 ^ (2 * p) - 1) := by
  have h := pow_period_mod (two_pow_period p x) (j / (2 * p)) (j % (2 * p))
  rw [Nat.div_add_mod] at h
  exact h.symm

private lemma two_pow_two_mul_sub_one_eq_mul (p : ℕ) :
    2 ^ (2 * p) - 1 = (2 ^ p - 1) * (2 ^ p + 1) := by
  have hsq : 2 ^ (2 * p) = 2 ^ p * 2 ^ p := by
    rw [show 2 * p = p + p by ring, pow_add]
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ p * 2 ^ p := Nat.mul_pos h1 h1
  rw [hsq]
  zify [h2, h1]
  ring

private lemma small_orb_mem {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hxIco : 1 ≤ x ∧ x < 2 ^ (2 * p) - 1)
    (hne_card : ((Finset.range (2 * p)).image (fun j => (2 ^ j * x) % (2 ^ (2 * p) - 1))).card ≠ 2 * p) :
    x ∈ ((Finset.Ico 1 (2 ^ p - 1)).image (fun k => (2 ^ p + 1) * k)) ∪
        {(2 ^ (2 * p) - 1) / 3, 2 * (2 ^ (2 * p) - 1) / 3} := by
  set m := 2 ^ (2 * p) - 1 with hm_def
  have hnotinj : ¬ Set.InjOn (fun j => (2 ^ j * x) % m) (Finset.range (2 * p) : Set ℕ) := by
    intro hinj
    have hc := Finset.card_image_of_injOn hinj
    rw [Finset.card_range] at hc
    exact hne_card hc
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnotinj
  rcases hnotinj with ⟨j₁, hj₁, j₂, hj₂, heqj, hne_j⟩
  have hex_d : ∃ d, 0 < d ∧ d < 2 * p ∧ (2 ^ d * x) % m = x % m := by
    have hstep_d : ∀ a b, a < b → b < 2 * p → (2 ^ a * x) % m = (2 ^ b * x) % m →
        (2 ^ (b - a) * x) % m = x % m := by
      intro a b hab hblt heqab
      have hmul : (2 ^ (2 * p - a) * ((2 ^ a * x) % m)) % m =
          (2 ^ (2 * p - a) * ((2 ^ b * x) % m)) % m := by rw [heqab]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod] at hmul
      have hL : 2 ^ (2 * p - a) * (2 ^ a * x) = 2 ^ (2 * p) * x := by
        rw [← mul_assoc, ← pow_add, show 2 * p - a + a = 2 * p by omega]
      have hR : 2 ^ (2 * p - a) * (2 ^ b * x) = 2 ^ (2 * p) * (2 ^ (b - a) * x) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
            show 2 * p - a + b = 2 * p + (b - a) by omega]
      rw [hL, hR, two_pow_period p x, two_pow_period p (2 ^ (b - a) * x)] at hmul
      exact hmul.symm
    rcases Nat.lt_or_gt_of_ne hne_j with hlt | hgt
    · exact ⟨j₂ - j₁, by omega, by omega, hstep_d j₁ j₂ hlt hj₂ heqj⟩
    · exact ⟨j₁ - j₂, by omega, by omega, hstep_d j₂ j₁ hgt hj₁ heqj.symm⟩
  rcases hex_d with ⟨d, hdpos, hdlt, hdmod⟩
  set g := Nat.gcd d (2 * p)
  have hgmod : (2 ^ g * x) % m = x % m :=
    pow_gcd_mod d (2 * p) hdmod (two_pow_period p x)
  have hgdvd : g ∣ 2 * p := Nat.gcd_dvd_right d (2 * p)
  have hgle : g ≤ d := Nat.le_of_dvd hdpos (Nat.gcd_dvd_left d (2 * p))
  have hgne : g ≠ 2 * p := by omega
  rcases Nat.dvd_mul.mp hgdvd with ⟨u, v, hu2, hvp, hguv⟩
  have hu_cases : u = 1 ∨ u = 2 := (Nat.dvd_prime Nat.prime_two).mp hu2
  have hv_cases : v = 1 ∨ v = p := (Nat.dvd_prime hp).mp hvp
  have hg_cases : g = 1 ∨ g = 2 ∨ g = p := by
    rcases hu_cases with rfl | rfl <;> rcases hv_cases with rfl | rfl
    · left; omega
    · right; right; omega
    · right; left; omega
    · exfalso; exact hgne (by omega)
  rw [Nat.mod_eq_of_lt hxIco.2] at hgmod
  rcases hg_cases with hg1 | hg2 | hgp
  · rw [hg1, pow_one] at hgmod
    by_cases h2x : 2 * x < m
    · rw [Nat.mod_eq_of_lt h2x] at hgmod; omega
    · have hsub : (2 * x) % m = 2 * x - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hgmod; omega
  · rw [hg2] at hgmod
    have h4x : (4 * x) % m = x := by simpa using hgmod
    have h3dvd : m ∣ 3 * x := by
      have hsub : 3 * x = 4 * x - x := by omega
      rw [hsub]
      have hmodeq : x ≡ 4 * x [MOD m] := by
        change x % m = (4 * x) % m
        rw [Nat.mod_eq_of_lt hxIco.2, h4x]
      exact (Nat.modEq_iff_dvd' (by omega : x ≤ 4 * x)).mp hmodeq
    rcases h3dvd with ⟨c, hc⟩
    have hc_ne0 : c ≠ 0 := by rintro rfl; omega
    have hc_lt3 : c < 3 := by
      by_contra hge
      have h1 : m * 3 ≤ m * c := Nat.mul_le_mul_left m (by omega)
      omega
    have hc_cases : c = 1 ∨ c = 2 := by omega
    apply Finset.mem_union_right
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc_cases with rfl | rfl
    · left; omega
    · right; omega
  · rw [hgp] at hgmod
    have h2p_ge : 2 ^ p ≥ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hp5
    have hmodeq : x ≡ 2 ^ p * x [MOD m] := by
      change x % m = (2 ^ p * x) % m
      rw [Nat.mod_eq_of_lt hxIco.2, hgmod]
    have hmdvd : m ∣ 2 ^ p * x - x :=
      (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left x (by omega))).mp hmodeq
    have hfact_m : m = (2 ^ p - 1) * (2 ^ p + 1) := two_pow_two_mul_sub_one_eq_mul p
    have hfact_r : 2 ^ p * x - x = (2 ^ p - 1) * x := by
      rw [Nat.sub_mul, one_mul]
    rw [hfact_m, hfact_r] at hmdvd
    have hdiv : (2 ^ p + 1) ∣ x :=
      (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 ^ p - 1)).mp hmdvd
    rcases hdiv with ⟨k, hk⟩
    apply Finset.mem_union_left
    simp only [Finset.mem_image, Finset.mem_Ico]
    refine ⟨k, ⟨?_, ?_⟩, hk.symm⟩
    · by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    · have hlt : (2 ^ p + 1) * k < (2 ^ p + 1) * (2 ^ p - 1) := by
        rw [← hk, mul_comm, ← hfact_m]
        exact hxIco.2
      exact Nat.lt_of_mul_lt_mul_left hlt

private lemma coset_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 * p * A006694 ((2 ^ (2 * p) - 1 - 1) / 2) ≤ (2 ^ (2 * p) - 1 - 1) + 2 * p * 2 ^ p := by
  set m := 2 ^ (2 * p) - 1 with hm_def
  have hpow_ge : 2 ^ (2 * p) ≥ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_odd : Odd m := by
    refine ⟨2 ^ (2 * p - 1) - 1, ?_⟩
    have h2 : 2 * 2 ^ (2 * p - 1) = 2 ^ (2 * p) := by
      conv_rhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (2 * p - 1) := Nat.one_le_two_pow
    omega
  have hm_eq : 2 * ((m - 1) / 2) + 1 = m := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  have hm_gt_2p : 2 * p < m := by
    have hg := growth_bound hp5
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hmul : 6 * p * 1 ≤ 6 * p * 2 ^ p := Nat.mul_le_mul_left (6 * p) h2p
    omega
  have hm_pos : 0 < m := by omega
  unfold A006694
  rw [hm_eq]
  set S := (Finset.Ico 1 m).filter (fun x => ∀ j < m, x ≤ (2 ^ j * x) % m)
  let orb : ℕ → Finset ℕ := fun x => (Finset.range (2 * p)).image (fun j => (2 ^ j * x) % m)
  have horb_sub : ∀ x ∈ S, orb x ⊆ Finset.Ico 1 m := by
    intro x hx y hy
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [orb, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with ⟨j, _, rfl⟩
    simp only [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hm_pos⟩
    by_contra hlt
    have hzero : (2 ^ j * x) % m = 0 := by omega
    have hdvd : m ∣ 2 ^ j * x := Nat.dvd_of_mod_eq_zero hzero
    have hcop2 : Nat.Coprime m 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hm_odd with ⟨k, hk⟩; omega)
    have hcop : Nat.Coprime m (2 ^ j) := hcop2.pow_right j
    have hmx : m ∣ x := hcop.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hmx
    omega
  have horb_disj : Set.PairwiseDisjoint (S : Set ℕ) orb := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    simp only [orb, Finset.mem_image, Finset.mem_range] at hy₁ hy₂
    rcases hy₁ with ⟨j₁, hj₁, rfl⟩
    rcases hy₂ with ⟨j₂, hj₂, hy₂⟩
    have hle_aux : ∀ a b ja jb,
        (1 ≤ a ∧ a < m) → (1 ≤ b ∧ b < m) →
        (∀ j < m, b ≤ (2 ^ j * b) % m) →
        ja < 2 * p → jb < 2 * p →
        (2 ^ ja * a) % m = (2 ^ jb * b) % m → b ≤ a := by
      intro a b ja jb ha _ hminb hja _ heq
      have hstep : (2 ^ (2 * p - ja) * ((2 ^ ja * a) % m)) % m =
          (2 ^ (2 * p - ja) * ((2 ^ jb * b) % m)) % m := by rw [heq]
      rw [Nat.mul_mod_mod, Nat.mul_mod_mod] at hstep
      have hL : 2 ^ (2 * p - ja) * (2 ^ ja * a) = 2 ^ (2 * p) * a := by
        rw [← mul_assoc, ← pow_add, show 2 * p - ja + ja = 2 * p by omega]
      have hR : 2 ^ (2 * p - ja) * (2 ^ jb * b) = 2 ^ (2 * p - ja + jb) * b := by
        rw [← mul_assoc, ← pow_add]
      rw [hL, hR, two_pow_period p a, Nat.mod_eq_of_lt ha.2,
          ← two_pow_mod_period p (2 * p - ja + jb) b, ← hm_def] at hstep
      have hklt : (2 * p - ja + jb) % (2 * p) < m :=
        lt_trans (Nat.mod_lt _ (by omega)) hm_gt_2p
      have hmin := hminb _ hklt
      omega
    have h1 : x₂ ≤ x₁ := hle_aux x₁ x₂ j₁ j₂ hx₁.1 hx₂.1 hx₂.2 hj₁ hj₂ hy₂.symm
    have h2 : x₁ ≤ x₂ := hle_aux x₂ x₁ j₂ j₁ hx₂.1 hx₁.1 hx₁.2 hj₂ hj₁ hy₂
    omega
  set S_full := S.filter (fun x => (orb x).card = 2 * p)
  set S_small := S.filter (fun x => (orb x).card ≠ 2 * p)
  have hcard_split : S.card = S_full.card + S_small.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [S_full, S_small, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S_full, S_small, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
  have hfull_bound : 2 * p * S_full.card ≤ m - 1 := by
    have hsub_full : S_full.biUnion orb ⊆ Finset.Ico 1 m := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
      exact horb_sub x (Finset.mem_of_mem_filter x hx) hyx
    have hdisj_full : Set.PairwiseDisjoint (S_full : Set ℕ) orb :=
      horb_disj.subset (by intro x hx; exact Finset.mem_of_mem_filter x hx)
    have hcard_bi : (S_full.biUnion orb).card = ∑ x ∈ S_full, (orb x).card :=
      Finset.card_biUnion hdisj_full
    have hsum : ∑ x ∈ S_full, (orb x).card = S_full.card * (2 * p) := by
      calc ∑ x ∈ S_full, (orb x).card
          = ∑ _x ∈ S_full, (2 * p) := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = S_full.card * (2 * p) := by simp
    have hle := Finset.card_le_card hsub_full
    rw [hcard_bi, hsum, Nat.card_Ico, mul_comm] at hle
    exact hle
  have hsmall_bound : S_small.card ≤ 2 ^ p := by
    let T1 : Finset ℕ := (Finset.Ico 1 (2 ^ p - 1)).image (fun k => (2 ^ p + 1) * k)
    let T2 : Finset ℕ := {m / 3, 2 * m / 3}
    have hsub_small : S_small ⊆ T1 ∪ T2 := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_filter x hx
      have hne_card : (orb x).card ≠ 2 * p := (Finset.mem_filter.mp hx).2
      have hxIco : 1 ≤ x ∧ x < m := Finset.mem_Ico.mp (Finset.mem_of_mem_filter x hxS)
      exact small_orb_mem hp hp5 hxIco hne_card
    have hcard_le := Finset.card_le_card hsub_small
    have hcard_u : (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    have hcard_T1 : T1.card ≤ 2 ^ p - 2 := by
      calc T1.card ≤ (Finset.Ico 1 (2 ^ p - 1)).card := Finset.card_image_le
        _ = 2 ^ p - 1 - 1 := Nat.card_Ico 1 (2 ^ p - 1)
        _ = 2 ^ p - 2 := by omega
    have hcard_T2 : T2.card ≤ 2 := by
      calc T2.card ≤ ({2 * m / 3} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have h2p_ge : 2 ^ p ≥ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hp5
    omega
  rw [hcard_split, mul_add]
  have h2 : 2 * p * S_small.card ≤ 2 * p * 2 ^ p := Nat.mul_le_mul_left (2 * p) hsmall_bound
  omega

private lemma mem_set_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let m := 2 ^ (2 * p) - 1
    Odd m ∧ 1 < m ∧ ¬ m.Prime ∧ A140607 ((m - 1) / 2) < m := by
  intro m
  have hpow_ge : 2 ^ (2 * p) ≥ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2p_ge : 2 ^ p ≥ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hp5
  have hm_odd : Odd m := by
    refine ⟨2 ^ (2 * p - 1) - 1, ?_⟩
    have h2 : 2 * 2 ^ (2 * p - 1) = 2 ^ (2 * p) := by
      conv_rhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (2 * p - 1) := Nat.one_le_two_pow
    omega
  have hm_gt1 : 1 < m := by omega
  have hm_not_prime : ¬ m.Prime := by
    have hfact : m = (2 ^ p - 1) * (2 ^ p + 1) := two_pow_two_mul_sub_one_eq_mul p
    rw [hfact]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hm_eq : 2 * ((m - 1) / 2) + 1 = m := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  refine ⟨hm_odd, hm_gt1, hm_not_prime, ?_⟩
  unfold A140607 A039649 A137576 A002326
  rw [hm_eq, orderOf_two_mod hp5]
  have htot : 3 * m.totient ≤ 2 * m := three_mul_totient_le (three_dvd_two_pow_two_mul_sub_one p)
  have hcos : 2 * p * A006694 ((m - 1) / 2) ≤ (m - 1) + 2 * p * 2 ^ p := coset_bound hp hp5
  have h3cos : 3 * (2 * p * A006694 ((m - 1) / 2)) ≤ 3 * (m - 1) + 6 * p * 2 ^ p := by linarith
  have hgrow : 6 * p * 2 ^ p + 4 < 2 ^ (2 * p) := growth_bound hp5
  omega

end OEISA140608Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a140608.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  rcases Nat.exists_infinite_primes (max N 5) with ⟨p, hple, hp⟩
  have hp5 : 5 ≤ p := le_trans (le_max_right N 5) hple
  have hpN : N ≤ p := le_trans (le_max_left N 5) hple
  refine ⟨2 ^ (2 * p) - 1, OEISA140608Proof.mem_set_of_prime hp hp5, ?_⟩
  have hgrow := OEISA140608Proof.growth_bound hp5
  have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hmul : 6 * p * 1 ≤ 6 * p * 2 ^ p := Nat.mul_le_mul_left (6 * p) h2p
  omega
