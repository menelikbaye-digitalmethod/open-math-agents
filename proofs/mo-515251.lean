import OMAStatements.S_mo_515251
import Mathlib

namespace Mo515251Proof

open Complex Real Filter Topology Finset BigOperators

/-! ### Pillar 1: Exact algebraic reduction to `∑_{r=1}^{p-1} r * legendreSym p r < 0` -/

 lemma q0 (m : ℕ) :
    6 * ∑ a ∈ Icc 1 m, a ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos _), mul_add, ih]
    ring

 lemma q1 (p : ℕ) (hp : 1 ≤ p) :
    2 * ∑ r ∈ Ico 1 p, r = p * (p - 1) := by
  induction p with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hn), mul_add, ih (by omega),
        Nat.add_sub_cancel]
      have h1 : 1 ≤ n := by omega
      zify [h1]
      ring

 lemma q2 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    24 * (p : ℤ) * (OMA.S_mo_515251.F p : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 5) -
        12 * ∑ r ∈ Ico 1 p, (r : ℤ) * legendreSym p r := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set m := (p - 1) / 2 with hm_def
  have hm_eq : 2 * m + 1 = p := by omega
  let S : Finset ℕ := (Icc 1 m).image (fun a ↦ a ^ 2 % p)
  have hS_inj : Set.InjOn (fun a ↦ a ^ 2 % p) (Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hmod : ((a : ZMod p) ^ 2) = ((b : ZMod p) ^ 2) := by
      have h1 : ((a ^ 2 % p : ℕ) : ZMod p) = ((b ^ 2 % p : ℕ) : ZMod p) := congrArg Nat.cast hab
      simpa [ZMod.natCast_mod] using h1
    have hmul : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
      linear_combination hmod
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · have heq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp hsub
      have ha_lt : a < p := by omega
      have hb_lt : b < p := by omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
      exact hval
    · have hdvd : p ∣ a + b := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
        exact hadd
      have hle : a + b < p := by omega
      have hpos : 0 < a + b := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hle)
  have hS_sub : S ⊆ Ico 1 p := by
    intro r hr
    rcases mem_image.mp hr with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Icc] at ha
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.mod_lt _ hp_pos⟩
    by_contra h0
    have hmod0 : a ^ 2 % p = 0 := by omega
    have hdvd : p ∣ a ^ 2 := Nat.dvd_of_mod_eq_zero hmod0
    have hdvd' : p ∣ a := hp.dvd_of_dvd_pow hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd') (by omega)
  have hmem_S : ∀ r ∈ Ico 1 p, r ∈ S ↔ IsSquare (r : ZMod p) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    constructor
    · intro hrS
      rcases mem_image.mp hrS with ⟨a, _, rfl⟩
      refine ⟨(a : ZMod p), ?_⟩
      rw [← sq, ZMod.natCast_mod]
      push_cast
      rfl
    · rintro ⟨x, hx⟩
      have hr0 : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
        exact hr0 hx
      have hxval_pos : 1 ≤ x.val := by
        have := x.val_lt
        by_contra h
        have hv0 : x.val = 0 := by omega
        apply hx0
        rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
      have hxval_lt : x.val < p := x.val_lt
      let a := if x.val ≤ m then x.val else p - x.val
      have ha_mem : a ∈ Icc 1 m := by
        rw [Finset.mem_Icc]
        dsimp only [a]
        split_ifs <;> omega
      refine mem_image.mpr ⟨a, ha_mem, ?_⟩
      have ha_sq : (a : ZMod p) ^ 2 = (r : ZMod p) := by
        have hx_cast : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
        dsimp only [a]
        split_ifs with hle
        · rw [hx_cast, sq, hx]
        · have hsub : ((p - x.val : ℕ) : ZMod p) = -x := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, hx_cast]
          rw [hsub, neg_sq, sq, hx]
      have hmod_eq : ((a ^ 2 % p : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [ZMod.natCast_mod]
        push_cast
        exact ha_sq
      have hval := congrArg ZMod.val hmod_eq
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast_of_lt hr.2] at hval
      exact hval
  have hsum_mod : ∑ a ∈ Icc 1 m, ((a ^ 2 % p : ℕ) : ℤ) = ∑ r ∈ S, (r : ℤ) := by
    rw [Finset.sum_image (by intro a ha b hb h; exact hS_inj ha hb h)]
  have hsum_leg :
      ∑ r ∈ Ico 1 p, (r : ℤ) + ∑ r ∈ Ico 1 p, (r : ℤ) * legendreSym p r =
        2 * ∑ r ∈ S, (r : ℤ) := by
    have h1 : ∀ r ∈ Ico 1 p,
        (r : ℤ) + (r : ℤ) * legendreSym p r = if r ∈ S then 2 * (r : ℤ) else 0 := by
      intro r hr
      have hr_ne : ((r : ℤ) : ZMod p) ≠ 0 := by
        rw [Finset.mem_Ico] at hr
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      by_cases hrS : r ∈ S
      · rw [if_pos hrS]
        have hsq : IsSquare ((r : ℤ) : ZMod p) := by
          rw [Int.cast_natCast]
          exact (hmem_S r hr).mp hrS
        have hleg : legendreSym p r = 1 := (legendreSym.eq_one_iff p hr_ne).mpr hsq
        rw [hleg]
        ring
      · rw [if_neg hrS]
        have hnsq : ¬ IsSquare ((r : ℤ) : ZMod p) := by
          rw [Int.cast_natCast]
          exact (hmem_S r hr).not.mp hrS
        have hleg : legendreSym p r = -1 := (legendreSym.eq_neg_one_iff p).mpr hnsq
        rw [hleg]
        ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hS_sub, ← Finset.mul_sum]
  have hdiv_mod : ∑ a ∈ Icc 1 m, a ^ 2 =
      p * OMA.S_mo_515251.F p + ∑ a ∈ Icc 1 m, (a ^ 2 % p) := by
    rw [OMA.S_mo_515251.F, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    exact (Nat.div_add_mod (a ^ 2) p).symm
  have hsq_nat := q0 m
  have hIco_nat := q1 p (by omega)
  have hsq_int : 24 * (∑ a ∈ Icc 1 m, (a ^ 2 : ℤ)) = (p : ℤ) * ((p : ℤ) ^ 2 - 1) := by
    have hcast : 6 * (∑ a ∈ Icc 1 m, (a ^ 2 : ℤ)) =
        (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
      have h := congrArg (Nat.cast (R := ℤ)) hsq_nat
      simpa [Nat.cast_sum] using h
    have hm_int : 2 * (m : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hm_eq
    have h4m : 4 * (m : ℤ) * ((m : ℤ) + 1) = (p : ℤ) ^ 2 - 1 := by
      rw [← hm_int]; ring
    calc 24 * ∑ a ∈ Icc 1 m, (a ^ 2 : ℤ)
        = 4 * (6 * ∑ a ∈ Icc 1 m, (a ^ 2 : ℤ)) := by ring
      _ = (4 * (m : ℤ) * ((m : ℤ) + 1)) * (2 * (m : ℤ) + 1) := by rw [hcast]; ring
      _ = ((p : ℤ) ^ 2 - 1) * (p : ℤ) := by rw [h4m, hm_int]
      _ = (p : ℤ) * ((p : ℤ) ^ 2 - 1) := by ring
  have hIco_int : 2 * ∑ r ∈ Ico 1 p, (r : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    have h1 : 1 ≤ p := by omega
    have hcast : (2 * ∑ r ∈ Ico 1 p, r : ℤ) = ((p * (p - 1) : ℕ) : ℤ) := by
      exact_mod_cast hIco_nat
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] at hcast
    simpa [Nat.cast_sum] using hcast
  have hdiv_int : ∑ a ∈ Icc 1 m, (a ^ 2 : ℤ) =
      (p : ℤ) * (OMA.S_mo_515251.F p : ℤ) + ∑ a ∈ Icc 1 m, ((a ^ 2 % p : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hdiv_mod
    simpa [Nat.cast_sum] using h
  linarith

/-! ### Pillar 2: The quadratic Dirichlet character `χ` mod `p` -/

 noncomputable def q3 (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

 lemma q4 (p : ℕ) [Fact p.Prime] (a : ℤ) :
    q3 p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp [q3, legendreSym]

 lemma q5 (p : ℕ) [Fact p.Prime] (a : ℕ) :
    q3 p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simpa using q4 p (a : ℤ)

 lemma q6 (p : ℕ) [Fact p.Prime] :
    (q3 p).IsQuadratic := by
  intro a
  by_cases ha : a = 0
  · left; simp [q3, ha]
  · rcases quadraticChar_dichotomy ha with h | h
    · right; left; simp [q3, h]
    · right; right; simp [q3, h]

 lemma q7 (p : ℕ) [Fact p.Prime] :
    (q3 p) ^ 2 = 1 :=
  (MulChar.isQuadratic_iff_sq_eq_one).mp (q6 p)

 lemma q8 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    q3 p (-1) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hq : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hp2, ZMod.card p]
    have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, hp4]
      rfl
    rw [h4]
    decide
  simp [q3, hq]

 lemma q9 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    q3 p ≠ 1 := by
  intro h
  have h1 := q8 p hp4
  rw [h, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

 lemma q10 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (x : ZMod p) :
    q3 p (-x) = -q3 p x := by
  rw [← neg_one_mul, map_mul, q8 p hp4, neg_one_mul]

 lemma q11 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ a : ZMod p, q3 p a = 0 :=
  MulChar.sum_eq_zero_of_ne_one (q9 p hp4)

 lemma q12 (p : ℕ) [Fact p.Prime] :
    (q3 p)⁻¹ = q3 p :=
  (q6 p).inv

 lemma q13 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (q3 p) ZMod.stdAddChar ^ 2 = -(p : ℂ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := gaussSum_sq (q9 p hp4)
    (q6 p) (ZMod.isPrimitive_stdAddChar p)
  rw [q8 p hp4, ZMod.card p] at h
  simpa using h

/-! ### Pillar 4: Schur's determinant proof of `gaussSum (quadDirChar p) stdAddChar = I * √p` -/

 noncomputable def zeta (p : ℕ) : ℂ := cexp (2 * π * I / (p : ℂ))

 lemma q14 (p : ℕ) [NeZero p] (n : ℕ) :
    zeta p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [zeta, ← Complex.exp_nat_mul]
  have h := ZMod.stdAddChar_coe (N := p) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  congr 1
  push_cast
  ring

 lemma q15 (p : ℕ) [NeZero p] : zeta p ^ p = 1 := by
  rw [q14, ZMod.natCast_self, AddChar.map_zero_eq_one]

 lemma q16 (p : ℕ) [NeZero p] (k : ℕ) :
    zeta p ^ k = 1 ↔ p ∣ k := by
  rw [q14, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff, ZMod.natCast_eq_zero_iff]

 lemma q17 (p : ℕ) [NeZero p] (m : ℕ) :
    ∑ j : Fin p, zeta p ^ (m * j.val) = if p ∣ m then (p : ℂ) else 0 := by
  have hterm : ∀ j : Fin p, zeta p ^ (m * j.val) = (zeta p ^ m) ^ j.val := by
    intro j; rw [pow_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (zeta p ^ m) ^ j) p]
  split_ifs with hdiv
  · have h1 : zeta p ^ m = 1 := (q16 p m).mpr hdiv
    simp [h1]
  · have hne : zeta p ^ m ≠ 1 := by
      intro h
      exact hdiv ((q16 p m).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, q15, one_pow, sub_self, zero_div]

 def q18 (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun j := (j.val : ZMod p)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv j := by
    ext
    exact ZMod.val_natCast_of_lt j.isLt
  right_inv x := ZMod.natCast_zmod_val x

 lemma q19 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ r : Fin p, zeta p ^ (r.val ^ 2) = gaussSum (q3 p) ZMod.stdAddChar := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have h2 : p ∣ 2 := hdvd
    have hle := Nat.le_of_dvd (by norm_num) h2
    have := hp.two_le
    omega
  have h1 : ∑ r : Fin p, zeta p ^ (r.val ^ 2) = ∑ r : ZMod p, ZMod.stdAddChar (r ^ 2) := by
    refine Fintype.sum_equiv (q18 p) _ _ fun r ↦ ?_
    rw [q14]
    simp [q18]
  rw [h1]
  have hfib : ∑ r : ZMod p, ZMod.stdAddChar (r ^ 2) =
      ∑ a : ZMod p, ((univ.filter (fun r : ZMod p ↦ r ^ 2 = a)).card : ℂ) *
        ZMod.stdAddChar a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : ZMod p ↦ r ^ 2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine sum_congr rfl fun a _ ↦ ?_
    have hcongr : ∑ r ∈ univ.filter (fun r : ZMod p ↦ r ^ 2 = a), ZMod.stdAddChar (r ^ 2) =
        ∑ _r ∈ univ.filter (fun r : ZMod p ↦ r ^ 2 = a), ZMod.stdAddChar a :=
      sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hcard : ∀ a : ZMod p,
      ((univ.filter (fun r : ZMod p ↦ r ^ 2 = a)).card : ℂ) = 1 + q3 p a := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hset : univ.filter (fun r : ZMod p ↦ r ^ 2 = 0) = {0} := by
        ext r; simp
      rw [hset, Finset.card_singleton, Nat.cast_one, MulChar.map_zero, add_zero]
    · by_cases hsq : IsSquare a
      · rcases hsq with ⟨x, rfl⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact ha0 (mul_zero 0)
        have hne : x ≠ -x := by
          intro h
          have : (2 : ZMod p) * x = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h2 | hx
          · exact hp2 h2
          · exact hx0 hx
        have hset : univ.filter (fun r : ZMod p ↦ r ^ 2 = x * x) = {x, -x} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h
            have hmul : (r - x) * (r + x) = 0 := by linear_combination h
            rcases mul_eq_zero.mp hmul with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left h2
          · rintro (rfl | rfl) <;> ring
        rw [hset, Finset.card_pair hne, Nat.cast_two]
        have hchi : q3 p (x * x) = 1 := by
          simp only [q3, MulChar.ringHomComp_apply]
          rw [quadraticChar_one_iff_isSquare ha0 |>.mpr ⟨x, rfl⟩]
          norm_num
        rw [hchi]
        norm_num
      · have hset : univ.filter (fun r : ZMod p ↦ r ^ 2 = a) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          exact hsq ⟨r, by rw [← sq, h]⟩
        rw [hset, Finset.card_empty, Nat.cast_zero]
        have hchi : q3 p a = -1 := by
          simp only [q3, MulChar.ringHomComp_apply]
          rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
          norm_num
        rw [hchi]
        ring
  simp_rw [hcard, add_mul, one_mul, Finset.sum_add_distrib]
  have hsum_add : ∑ a : ZMod p, ZMod.stdAddChar a = 0 := by
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro h
    have h1 := DFunLike.congr_fun h (1 : ZMod p)
    simp only [AddChar.one_apply] at h1
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h1
    exact one_ne_zero h1
  rw [hsum_add, zero_add]
  rfl

 lemma q20 (p : ℕ) :
    2 * ∑ i : Fin p, (Ioi i).card = p * (p - 1) := by
  have hcard : ∀ i : Fin p, (Ioi i).card = p - 1 - i.val := by
    intro i
    have h1 : Ioi i = (Ioo i.val p).attach.map
        ⟨fun x ↦ ⟨x.1, (mem_Ioo.mp x.2).2⟩, fun x y h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Ioo]
      constructor
      · intro hij
        exact ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩
      · rintro ⟨k, ⟨hik, hkp⟩, hkj⟩
        rw [← hkj]
        exact hik
    rw [h1, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p - 1 - i) p]
  clear hcard
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_zero]
      have hcongr : ∑ x ∈ range n, (n - x) = ∑ x ∈ range n, (n - 1 - x + 1) := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, mul_add, ih]
      have h1 : 1 ≤ n := by omega
      zify [h1]
      ring

 lemma q21 (p : ℕ) :
    2 * ∑ i : Fin p, i.val = p * (p - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) p]
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
      have h1 : 1 ≤ n := by omega
      zify [h1]
      ring

 lemma q22 (p : ℕ) :
    ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) = (p - 1) * ∑ i : Fin p, i.val := by
  have h2 : 2 * ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) =
      2 * ((p - 1) * ∑ i : Fin p, i.val) := by
    have hsplit : ∀ i : Fin p,
        ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) =
          (∑ j ∈ Ioi i, (j.val + i.val)) + ∑ j ∈ Iio i, (j.val + i.val) := by
      intro i
      rw [← Finset.sum_filter]
      have hfilt : univ.filter (fun j : Fin p ↦ i ≠ j) = Ioi i ∪ Iio i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Ioi i) (Iio i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Ioi] at hj1
        rw [Finset.mem_Iio] at hj2
        exact lt_asymm hj1 hj2
      rw [hfilt, Finset.sum_union hdisj]
    have hsymm : ∑ i : Fin p, ∑ j ∈ Iio i, (j.val + i.val) =
        ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) := by
      have hl : ∑ i : Fin p, ∑ j ∈ Iio i, (j.val + i.val) =
          ∑ i : Fin p, ∑ j : Fin p, if j < i then j.val + i.val else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp
      have hr : ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) =
          ∑ i : Fin p, ∑ j : Fin p, if i < j then j.val + i.val else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp
      rw [hl, hr, Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have htotal : ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) +
        ∑ i : Fin p, (i.val + i.val) = ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hdiag : ∑ j : Fin p, (if i = j then j.val + i.val else 0) = i.val + i.val := by
        simp
      rw [← hdiag, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j <;> simp [h]
    have hall : ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) = 2 * p * ∑ i : Fin p, i.val := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hdiag2 : ∑ i : Fin p, (i.val + i.val) = 2 * ∑ i : Fin p, i.val := by
      rw [Finset.sum_add_distrib, two_mul]
    have hsum_ne : ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) =
        2 * ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hsymm, two_mul]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have hmul : 2 * ((p - 1) * ∑ i : Fin p, i.val) + 2 * ∑ i : Fin p, i.val =
          2 * p * ∑ i : Fin p, i.val := by
        calc 2 * ((p - 1) * ∑ i : Fin p, i.val) + 2 * ∑ i : Fin p, i.val
            = 2 * ((p - 1 + 1) * ∑ i : Fin p, i.val) := by ring
          _ = 2 * (p * ∑ i : Fin p, i.val) := by rw [Nat.sub_add_cancel hp1]
          _ = 2 * p * ∑ i : Fin p, i.val := by ring
      omega
  omega

 lemma q23 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (q3 p) ZMod.stdAddChar = I * (Real.sqrt p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set k := (p - 3) / 4 with hk_def
  have hpk : p = 4 * k + 3 := by omega
  set g : ℂ := gaussSum (q3 p) ZMod.stdAddChar
  set sp : ℂ := (Real.sqrt p : ℂ)
  have hsp_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)
  have hsp_ne : sp ≠ 0 := ofReal_ne_zero.mpr hsp_pos.ne'
  have hsp_sq : sp ^ 2 = (p : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), ofReal_natCast]
  -- Step 1: g = ± I * √p
  have hg_sq : g ^ 2 = -(p : ℂ) := q13 p hp4
  have hg_pm : g = I * sp ∨ g = -(I * sp) := by
    have hmul : (g - I * sp) * (g + I * sp) = 0 := by
      calc (g - I * sp) * (g + I * sp)
          = g ^ 2 - I ^ 2 * sp ^ 2 := by ring
        _ = -(p : ℂ) - (-1) * (p : ℂ) := by rw [hg_sq, I_sq, hsp_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  -- Step 2: DFT matrix N and normalized matrix M = sp⁻¹ • N
  let N : Matrix (Fin p) (Fin p) ℂ := Matrix.vandermonde (fun j : Fin p ↦ zeta p ^ j.val)
  let M : Matrix (Fin p) (Fin p) ℂ := sp⁻¹ • N
  let negFin : Fin p → Fin p := fun j ↦
    if h : j.val = 0 then ⟨0, hp_pos⟩ else ⟨p - j.val, by omega⟩
  have hnegFin_invol : ∀ j : Fin p, negFin (negFin j) = j := by
    intro j
    ext
    dsimp only [negFin]
    split_ifs with h1 h2 h3
    · exact h1.symm
    · simp at h2
    · exfalso; have := j.isLt; simp only at h3; omega
    · simp only; have := j.isLt; omega
  have hnegFin_dvd : ∀ j m : Fin p, p ∣ (j.val + m.val) ↔ m = negFin j := by
    intro j m
    constructor
    · intro hdiv
      ext
      dsimp only [negFin]
      split_ifs with h0
      · rw [h0, zero_add] at hdiv
        rcases eq_or_ne m.val 0 with hm0 | hm0
        · exact hm0
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdiv) (not_le.mpr m.isLt)
      · have hlt : j.val + m.val < 2 * p := by have := j.isLt; have := m.isLt; omega
        have hpos : 0 < j.val + m.val := by omega
        rcases hdiv with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        change m.val = p - j.val
        omega
    · rintro rfl
      dsimp only [negFin]
      split_ifs with h0
      · simp [h0]
      · have : j.val + (p - j.val) = p := by have := j.isLt; omega
        rw [this]
  let P : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j l : Fin p ↦ if l = negFin j then 1 else 0
  have hM_sq : M * M = P := by
    ext j l
    simp only [M, N, P, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vandermonde_apply, Matrix.of_apply]
    have hfactor : ∑ m : Fin p, sp⁻¹ * (zeta p ^ j.val) ^ m.val * (sp⁻¹ * (zeta p ^ m.val) ^ l.val) =
        (p : ℂ)⁻¹ * ∑ m : Fin p, zeta p ^ ((j.val + l.val) * m.val) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      have hpow : (zeta p ^ j.val) ^ m.val * (zeta p ^ m.val) ^ l.val =
          zeta p ^ ((j.val + l.val) * m.val) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      have hinv : sp⁻¹ * sp⁻¹ = (p : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, hsp_sq]
      calc sp⁻¹ * (zeta p ^ j.val) ^ m.val * (sp⁻¹ * (zeta p ^ m.val) ^ l.val)
          = (sp⁻¹ * sp⁻¹) * ((zeta p ^ j.val) ^ m.val * (zeta p ^ m.val) ^ l.val) := by ring
        _ = (p : ℂ)⁻¹ * zeta p ^ ((j.val + l.val) * m.val) := by rw [hinv, hpow]
    rw [hfactor, q17]
    by_cases h : p ∣ (j.val + l.val)
    · rw [if_pos h, if_pos ((hnegFin_dvd j l).mp h)]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
    · rw [if_neg h, if_neg ((hnegFin_dvd j l).not.mp h), mul_zero]
  have hP_sq : P * P = 1 := by
    ext j l
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (negFin j)]
    · simp only [↓reduceIte, one_mul, hnegFin_invol]
      by_cases h : j = l <;> simp [h, eq_comm]
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (mem_univ _) h
  have hM4 : M ^ 4 = 1 := by
    calc M ^ 4 = (M * M) * (M * M) := by noncomm_ring
      _ = P * P := by rw [hM_sq]
      _ = 1 := hP_sq
  have hP_trace : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, hp_pos⟩ : Fin p)]
    · simp [negFin]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hne : j ≠ negFin j := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [negFin] at hv
        rw [dif_neg hj0] at hv
        change j.val = p - j.val at hv
        have hjlt := j.isLt
        omega
      simp [hne]
    · intro h
      exact absurd (mem_univ _) h
  have hM_trace : M.trace = sp⁻¹ * g := by
    simp only [Matrix.trace, Matrix.diag, M, N, Matrix.smul_apply, smul_eq_mul,
      Matrix.vandermonde_apply, ← Finset.mul_sum]
    congr 1
    change ∑ r : Fin p, (zeta p ^ r.val) ^ r.val = gaussSum (q3 p) ZMod.stdAddChar
    rw [← q19 p hp4]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, sq]
  -- Step 3: Diagonalize f = Matrix.toLin' M via its 4 eigenspaces
  let f : Module.End ℂ (Fin p → ℂ) := Matrix.toLin' M
  have hf4 : f ^ 4 = 1 := by
    change (Matrix.toLin' M) ^ 4 = 1
    rw [← Matrix.toLin'_pow, hM4, Matrix.toLin'_one]
    rfl
  have hf4_apply : ∀ v : Fin p → ℂ, f (f (f (f v))) = v := by
    intro v
    have h := LinearMap.congr_fun hf4 v
    simpa [Module.End.pow_apply] using h
  let μ : Fin 4 → ℂ := ![1, -1, I, -I]
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ, Complex.ext_iff] at hij ⊢ <;> norm_num at hij
  let V : Fin 4 → Submodule ℂ (Fin p → ℂ) := fun t ↦ f.eigenspace (μ t)
  have hIndep : iSupIndep V := f.eigenspaces_iSupIndep.comp hμ_inj
  have hTop : ⨆ t : Fin 4, V t = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v0 : Fin p → ℂ := (1 / 4 : ℂ) • (v + f v + f (f v) + f (f (f v)))
    let v1 : Fin p → ℂ := (1 / 4 : ℂ) • (v - f v + f (f v) - f (f (f v)))
    let v2 : Fin p → ℂ := (1 / 4 : ℂ) • (v - I • f v - f (f v) + I • f (f (f v)))
    let v3 : Fin p → ℂ := (1 / 4 : ℂ) • (v + I • f v - f (f v) - I • f (f (f v)))
    have hv0 : v0 ∈ V 0 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, Matrix.cons_val_zero, v0, map_smul, map_add, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hv1 : v1 ∈ V 1 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, Matrix.cons_val_one, Matrix.cons_val_zero, v1, map_smul, map_add, map_sub,
        hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hv2 : v2 ∈ V 2 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, v2, map_smul,
        map_add, map_sub, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((1 / 4 : ℂ) * f v i - (1 / 4 : ℂ) * f (f (f v)) i) * I_sq
    have hv3 : v3 ∈ V 3 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, v3, map_smul,
        map_add, map_sub, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((1 / 4 : ℂ) * f v i - (1 / 4 : ℂ) * f (f (f v)) i) * I_sq
    have hv_sum : v0 + v1 + v2 + v3 = v := by
      ext i
      simp only [v0, v1, v2, v3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hv_sum]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 hv0) (Submodule.mem_iSup_of_mem 1 hv1))
      (Submodule.mem_iSup_of_mem 2 hv2)) (Submodule.mem_iSup_of_mem 3 hv3)
  have hInt : DirectSum.IsInternal V := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hIndep, hTop⟩
  let d : Fin 4 → ℕ := fun t ↦ Module.finrank ℂ (V t)
  let B : Module.Basis (Σ t : Fin 4, Fin (d t)) ℂ (Fin p → ℂ) :=
    hInt.collectedBasis (fun t ↦ Module.finBasis ℂ (V t))
  have hB_eig : ∀ idx : Σ t : Fin 4, Fin (d t), f (B idx) = μ idx.1 • B idx := fun idx ↦
    Module.End.mem_eigenspace_iff.mp (hInt.collectedBasis_mem _ idx)
  have htoMat_f : LinearMap.toMatrix B B f = Matrix.diagonal (fun idx ↦ μ idx.1) := by
    ext idx₁ idx₂
    rw [LinearMap.toMatrix_apply, hB_eig, map_smul, Finsupp.smul_apply, smul_eq_mul,
      B.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : idx₁ = idx₂
    · subst h; simp
    · simp [h, eq_comm]
  have htoMat_f2 : LinearMap.toMatrix B B (f ^ 2) = Matrix.diagonal (fun idx ↦ (μ idx.1) ^ 2) := by
    rw [sq, LinearMap.toMatrix_mul, htoMat_f, ← sq, Matrix.diagonal_pow]
    rfl
  have hcard_sum : d 0 + d 1 + d 2 + d 3 = p := by
    have h1 : Fintype.card (Σ t : Fin 4, Fin (d t)) = p := by
      rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    simpa [Fintype.card_sigma, Fin.sum_univ_four] using h1
  have htr_f : M.trace = (d 0 : ℂ) - (d 1 : ℂ) + ((d 2 : ℂ) - (d 3 : ℂ)) * I := by
    have h1 : M.trace = LinearMap.trace ℂ (Fin p → ℂ) f := (Matrix.trace_toLin'_eq M).symm
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ B f, htoMat_f, Matrix.trace_diagonal,
      Fintype.sum_sigma, Fin.sum_univ_four]
    simp [μ]
    ring
  have htr_f2 : (1 : ℂ) = (d 0 : ℂ) + (d 1 : ℂ) - (d 2 : ℂ) - (d 3 : ℂ) := by
    have h1 : (1 : ℂ) = (M ^ 2).trace := by rw [sq, hM_sq, hP_trace]
    have h2 : (M ^ 2).trace = LinearMap.trace ℂ (Fin p → ℂ) (f ^ 2) := by
      have hpow : f ^ 2 = Matrix.toLin' (M ^ 2) := by
        change (Matrix.toLin' M) ^ 2 = Matrix.toLin' (M ^ 2)
        rw [← Matrix.toLin'_pow]
      rw [hpow, Matrix.trace_toLin'_eq]
    rw [h1, h2, LinearMap.trace_eq_matrix_trace ℂ B (f ^ 2), htoMat_f2, Matrix.trace_diagonal,
      Fintype.sum_sigma, Fin.sum_univ_four]
    simp [μ]
    ring
  have hdet_f : M.det = (-1 : ℂ) ^ (d 1) * I ^ (d 2) * (-I) ^ (d 3) := by
    have h1 : M.det = LinearMap.det f := (LinearMap.det_toLin' M).symm
    rw [h1, ← LinearMap.det_toMatrix B f, htoMat_f, Matrix.det_diagonal,
      Fintype.prod_sigma, Fin.prod_univ_four]
    simp [μ, mul_assoc]
  -- Step 4: Evaluate N.det via Matrix.det_vandermonde
  have hN_det : ∃ R : ℝ, 0 < R ∧ N.det = (R : ℂ) * (-1 : ℂ) ^ (k + 1) * I := by
    let R : ℝ := ∏ i : Fin p, ∏ j ∈ Ioi i,
      (2 * Real.sin (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)))
    have hR_pos : 0 < R := by
      refine prod_pos fun i _ ↦ prod_pos fun j hj ↦ ?_
      rw [Finset.mem_Ioi] at hj
      have hij : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
        have : i.val < j.val := hj
        have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr this
        linarith
      have hjp : (j.val : ℝ) - (i.val : ℝ) < (p : ℝ) := by
        have h1 : (j.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr j.isLt
        have h2 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        linarith
      have harg_pos : 0 < π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ) := by positivity
      have harg_lt : π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ) < π := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hp_pos)]
        nlinarith [Real.pi_pos]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
    refine ⟨R, hR_pos, ?_⟩
    rw [Matrix.det_vandermonde]
    have hfactor : ∀ i : Fin p, ∀ j ∈ Ioi i,
        zeta p ^ j.val - zeta p ^ i.val =
          ((2 * Real.sin (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
            (I * cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
      intro i j _
      rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      push_cast
      rw [Complex.sin]
      set a : ℂ := ↑π * (↑j.val - ↑i.val) / ↑p * I
      set b : ℂ := I * ↑π * (↑j.val + ↑i.val) / ↑p
      have hneg : -(↑π * (↑j.val - ↑i.val) / ↑p) * I = -a := by simp [a]
      rw [hneg]
      have h1 : ↑j.val * (2 * ↑π * I / ↑p) = a + b := by simp only [a, b]; ring
      have h2 : ↑i.val * (2 * ↑π * I / ↑p) = -a + b := by simp only [a, b]; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add]
      linear_combination -(cexp (-a) - cexp a) * cexp b * I_sq
    have hprod_eq : ∏ i : Fin p, ∏ j ∈ Ioi i, (zeta p ^ j.val - zeta p ^ i.val) =
        (R : ℂ) * (∏ i : Fin p, ∏ j ∈ Ioi i, I) *
          (∏ i : Fin p, ∏ j ∈ Ioi i,
            cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
      have h1 : ∀ i : Fin p, ∏ j ∈ Ioi i, (zeta p ^ j.val - zeta p ^ i.val) =
          (∏ j ∈ Ioi i,
            ((2 * Real.sin (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ)) *
          ((∏ j ∈ Ioi i, I) *
            ∏ j ∈ Ioi i, cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
        intro i
        rw [Finset.prod_congr rfl (hfactor i), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp_rw [h1, Finset.prod_mul_distrib]
      have hR_cast : (R : ℂ) = ∏ i : Fin p, ∏ j ∈ Ioi i,
          ((2 * Real.sin (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) := by
        dsimp only [R]
        rw [ofReal_prod]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [ofReal_prod]
      rw [hR_cast]
      ring
    rw [hprod_eq]
    have hI_prod : ∏ i : Fin p, ∏ _j ∈ Ioi i, I = (-1 : ℂ) ^ (k + 1) * I := by
      simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      have hsum_card : ∑ i : Fin p, (Ioi i).card = 4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3 := by
        have h2 := q20 p
        have hp1 : p - 1 = 4 * k + 2 := by omega
        have h2' : 2 * ∑ i : Fin p, (Ioi i).card =
            2 * (4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3) := by
          rw [h2, hp1, hpk]
          ring
        exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) h2'
      rw [hsum_card, pow_add, pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_mul, I_sq,
        show (I : ℂ) ^ 3 = -I by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, I_sq, pow_one]; ring,
        pow_succ]
      ring
    have hexp_prod : ∏ i : Fin p, ∏ j ∈ Ioi i,
        cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ)) = 1 := by
      simp_rw [← Complex.exp_sum]
      have hsum_exp : ∑ i : Fin p, ∑ j ∈ Ioi i,
          I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ) =
          (((2 * k + 1) ^ 2 : ℕ) : ℂ) * (2 * π * I) := by
        have hnat : ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) = p * (2 * (2 * k + 1) ^ 2) := by
          rw [q22]
          have hfv := q21 p
          have hp1 : p - 1 = 4 * k + 2 := by omega
          have hfv2 : ∑ i : Fin p, i.val = p * (2 * k + 1) := by nlinarith
          rw [hp1, hfv2]
          ring
        have hcast : ∑ i : Fin p, ∑ j ∈ Ioi i, (((j.val : ℝ) + (i.val : ℝ) : ℝ) : ℂ) =
            (p : ℂ) * (2 * (((2 * k + 1) ^ 2 : ℕ) : ℂ)) := by
          have h := congrArg (Nat.cast (R := ℂ)) hnat
          simpa [Nat.cast_sum] using h
        have hpull : ∑ i : Fin p, ∑ j ∈ Ioi i,
            I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ) =
            (I * π / (p : ℂ)) *
              ∑ i : Fin p, ∑ j ∈ Ioi i, (((j.val : ℝ) + (i.val : ℝ) : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
        rw [hpull, hcast]
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp_ne]
      rw [hsum_exp]
      exact Complex.exp_nat_mul_two_pi_mul_I ((2 * k + 1) ^ 2)
    rw [hI_prod, hexp_prod, mul_one, mul_assoc]
  -- Step 5: Rule out g = -(I * √p) by comparing the two expressions for M.det
  rcases hg_pm with hpos | hneg
  · exact hpos
  · exfalso
    have htr_val : M.trace = -I := by
      rw [hM_trace, hneg]
      field_simp [hsp_ne]
    rw [htr_val] at htr_f
    have hre1 : (d 0 : ℝ) - (d 1 : ℝ) = 0 := by
      have h := congrArg Complex.re htr_f
      simp at h
      linarith
    have him1 : (d 2 : ℝ) - (d 3 : ℝ) = -1 := by
      have h := congrArg Complex.im htr_f
      simp at h
      linarith
    have hre2 : (d 0 : ℝ) + (d 1 : ℝ) - (d 2 : ℝ) - (d 3 : ℝ) = 1 := by
      have h := congrArg Complex.re htr_f2
      simp at h
      linarith
    have hsumR : (d 0 : ℝ) + (d 1 : ℝ) + (d 2 : ℝ) + (d 3 : ℝ) = 4 * (k : ℝ) + 3 := by
      have h : (d 0 + d 1 + d 2 + d 3 : ℝ) = (p : ℝ) := by exact_mod_cast hcard_sum
      have hpR : (p : ℝ) = 4 * (k : ℝ) + 3 := by exact_mod_cast hpk
      linarith
    have hd1 : d 1 = k + 1 := by
      have : (d 1 : ℝ) = (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hd2 : d 2 = k := by
      have : (d 2 : ℝ) = (k : ℝ) := by linarith
      exact_mod_cast this
    have hd3 : d 3 = k + 1 := by
      have : (d 3 : ℝ) = (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hM_det_eig : M.det = -((-1 : ℂ) ^ (k + 1) * I) := by
      have hII : I ^ k * (-I) ^ k = 1 := by
        rw [← mul_pow, show I * (-I) = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_pow]
      rw [hdet_f, hd1, hd2, hd3, pow_succ (-I)]
      calc (-1 : ℂ) ^ (k + 1) * I ^ k * ((-I) ^ k * -I)
          = (-1 : ℂ) ^ (k + 1) * (I ^ k * (-I) ^ k) * (-I) := by ring
        _ = (-1 : ℂ) ^ (k + 1) * 1 * (-I) := by rw [hII]
        _ = -((-1 : ℂ) ^ (k + 1) * I) := by ring
    rcases hN_det with ⟨R, hR_pos, hN_det_eq⟩
    have hM_det_vand : M.det = (((Real.sqrt p)⁻¹ ^ p * R : ℝ) : ℂ) * ((-1 : ℂ) ^ (k + 1) * I) := by
      rw [Matrix.det_smul, Fintype.card_fin, hN_det_eq]
      push_cast
      ring
    have hcoeff_ne : (-1 : ℂ) ^ (k + 1) * I ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) I_ne_zero
    have heq_neg : (((Real.sqrt p)⁻¹ ^ p * R : ℝ) : ℂ) = -1 := by
      apply mul_right_cancel₀ hcoeff_ne
      rw [← hM_det_vand, hM_det_eig]
      ring
    have hre_neg : (Real.sqrt p)⁻¹ ^ p * R = -1 := by
      have h := congrArg Complex.re heq_neg
      rw [ofReal_re, neg_re, one_re] at h
      exact h
    have hpos_val : 0 < (Real.sqrt p)⁻¹ ^ p * R := by positivity
    linarith

/-! ### Pillar 3: `L(1, χ) > 0` and `g(χ) * L(1, χ) = -(I * π / p) * ∑_{k=1}^{p-1} k * χ(k)` -/

section LFunctionPart

open scoped ComplexOrder

 lemma q24 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    0 < ((q3 p).LFunction 1).re ∧ ((q3 p).LFunction 1).im = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := q3 p
  have hχ_sq : χ ^ 2 = 1 := q7 p
  have hχ_ne : χ ≠ 1 := q9 p hp4
  have hpos_gt : ∀ x : ℝ, 1 < x →
      0 < (χ.LFunction (x : ℂ)).re ∧ (χ.LFunction (x : ℂ)).im = 0 := by
    intro x hx
    have hxC : 1 < ((x : ℂ)).re := by simpa using hx
    have hprod_eq : riemannZeta (x : ℂ) * χ.LFunction (x : ℂ) = LSeries χ.zetaMul (x : ℂ) := by
      rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
      · rw [χ.LFunction_eq_LSeries hxC]
        congr 1
        · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hxC,
            ← ArithmeticFunction.natCoe_apply]
        · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply (x : ℂ)
      · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hxC
      · exact (LSeriesSummable_congr _ fun h ↦
          (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
            ZMod.LSeriesSummable_of_one_lt_re χ hxC
    have hprod_pos : (0 : ℂ) < LSeries χ.zetaMul (x : ℂ) := by
      refine LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ_sq) ?_ ?_
      · rw [χ.isMultiplicative_zetaMul.map_one]
        exact zero_lt_one
      · have hab : LSeries.abscissaOfAbsConv χ.zetaMul ≤ (1 : EReal) :=
          LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h ↦
            χ.LSeriesSummable_zetaMul h
        exact hab.trans_lt (EReal.coe_lt_coe_iff.mpr hx)
    have hzeta_pos : (0 : ℂ) < riemannZeta (x : ℂ) := by
      rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hxC]
      refine LSeries.positive (fun n ↦ ?_) ?_ ?_
      · simp only [ArithmeticFunction.zeta_apply]
        split_ifs <;> simp
      · simp
      · have hab : LSeries.abscissaOfAbsConv (fun n ↦ ((ArithmeticFunction.zeta n : ℕ) : ℂ)) ≤
            (1 : EReal) :=
          LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h ↦
            ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
        exact hab.trans_lt (EReal.coe_lt_coe_iff.mpr hx)
    rw [← hprod_eq] at hprod_pos
    have hz_re : 0 < (riemannZeta (x : ℂ)).re := (Complex.lt_def.mp hzeta_pos).1
    have hz_im : (riemannZeta (x : ℂ)).im = 0 := (Complex.lt_def.mp hzeta_pos).2.symm
    have hp_re : 0 < (riemannZeta (x : ℂ) * χ.LFunction (x : ℂ)).re := (Complex.lt_def.mp hprod_pos).1
    have hp_im : (riemannZeta (x : ℂ) * χ.LFunction (x : ℂ)).im = 0 :=
      (Complex.lt_def.mp hprod_pos).2.symm
    rw [Complex.mul_re, hz_im, zero_mul, sub_zero] at hp_re
    rw [Complex.mul_im, hz_im, zero_mul, add_zero] at hp_im
    refine ⟨?_, ?_⟩
    · nlinarith
    · exact (mul_eq_zero.mp hp_im).resolve_left hz_re.ne'
  have hcont : Continuous (fun x : ℝ ↦ χ.LFunction (x : ℂ)) :=
    (DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp continuous_ofReal
  have htend_re : Tendsto (fun x : ℝ ↦ (χ.LFunction (x : ℂ)).re) (𝓝[>] (1 : ℝ))
      (𝓝 ((χ.LFunction 1).re)) := by
    have h := ((Complex.continuous_re.comp hcont).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa [Function.comp_def] using h
  have htend_im : Tendsto (fun x : ℝ ↦ (χ.LFunction (x : ℂ)).im) (𝓝[>] (1 : ℝ))
      (𝓝 ((χ.LFunction 1).im)) := by
    have h := ((Complex.continuous_im.comp hcont).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa [Function.comp_def] using h
  have hre_nonneg : 0 ≤ (χ.LFunction 1).re := by
    refine ge_of_tendsto htend_re ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hpos_gt x hx).1.le
  have him_zero : (χ.LFunction 1).im = 0 := by
    refine tendsto_nhds_unique htend_im ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hpos_gt x hx).2.symm
  have hne : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne
  have hre_ne : (χ.LFunction 1).re ≠ 0 := by
    intro h0
    apply hne
    exact Complex.ext h0 him_zero
  exact ⟨lt_of_le_of_ne hre_nonneg hre_ne.symm, him_zero⟩

end LFunctionPart

 noncomputable def q25 (p : ℕ) [Fact p.Prime] (n : ℕ) : ℂ :=
  ∑ m ∈ range n, q3 p ((m + 1 : ℕ) : ZMod p)

 lemma q26 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (n : ℕ) :
    q25 p (n + p) = q25 p n := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  simp only [q25, Finset.sum_range_add, add_eq_left]
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ q3 p ((n + m + 1 : ℕ) : ZMod p)) p]
  have hsum : ∑ m : Fin p, q3 p ((n + m.val + 1 : ℕ) : ZMod p) =
      ∑ a : ZMod p, q3 p a := by
    refine Fintype.sum_equiv ((q18 p).trans (Equiv.addLeft ((n + 1 : ℕ) : ZMod p))) _ _
      fun m ↦ ?_
    simp only [Equiv.trans_apply, Equiv.coe_addLeft, q18, Equiv.coe_fn_mk]
    congr 1
    push_cast
    ring
  rw [hsum, q11 p hp4]

 lemma q27 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (n : ℕ) :
    q25 p n = q25 p (n % p) := by
  have hq : ∀ q : ℕ, q25 p (n % p + p * q) = q25 p (n % p) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, q26 p hp4, ih]
  have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
  conv_lhs => rw [hdiv]
  exact hq (n / p)

 lemma q28 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (n : ℕ) :
    ‖q25 p n‖ ≤ (p : ℝ) := by
  have hp : p.Prime := Fact.out
  rw [q27 p hp4 n]
  calc ‖∑ m ∈ range (n % p), q3 p ((m + 1 : ℕ) : ZMod p)‖
      ≤ ∑ m ∈ range (n % p), ‖q3 p ((m + 1 : ℕ) : ZMod p)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ range (n % p), (1 : ℝ) := by
        refine sum_le_sum fun m _ ↦ ?_
        exact (q3 p).norm_le_one _
    _ = ((n % p : ℕ) : ℝ) := by simp
    _ ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.mod_lt n hp.pos).le

 lemma q29 (p : ℕ) [Fact p.Prime] (c : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ range N, q3 p ((n + 1 : ℕ) : ZMod p) * c n =
      q25 p N * c N +
        ∑ n ∈ range N, q25 p (n + 1) * (c n - c (n + 1)) := by
  induction N with
  | zero => simp [q25]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hstep : q25 p (N + 1) =
        q25 p N + q3 p ((N + 1 : ℕ) : ZMod p) := by
      simp [q25, Finset.sum_range_succ]
    rw [hstep]
    ring

 lemma q30 {x s : ℝ} (hx : 1 ≤ x) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    0 ≤ x ^ (-s) - (x + 1) ^ (-s) ∧ x ^ (-s) - (x + 1) ^ (-s) ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hq0 : 0 ≤ x / (x + 1) := by positivity
  have hq1 : x / (x + 1) ≤ 1 := (div_le_one hx1).mpr (by linarith)
  have hfactor : (x + 1) ^ (-s) = x ^ (-s) * (x / (x + 1)) ^ s := by
    rw [Real.div_rpow hx0.le hx1.le, Real.rpow_neg hx0.le, Real.rpow_neg hx1.le]
    have hxs : x ^ s ≠ 0 := (Real.rpow_pos_of_pos hx0 s).ne'
    field_simp [hxs]
  have hle1 : (x / (x + 1)) ^ s ≤ 1 := Real.rpow_le_one hq0 hq1 (by linarith)
  have hge2 : (x / (x + 1)) ^ (2 : ℝ) ≤ (x / (x + 1)) ^ s :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) hq1 hs2
  have hsq : (x / (x + 1)) ^ (2 : ℝ) = (x / (x + 1)) ^ (2 : ℕ) := by norm_cast
  have h1sub : 1 - (x / (x + 1)) ^ s ≤ 2 / x := by
    have h1 : 1 - (x / (x + 1)) ^ (2 : ℕ) ≤ 2 / x := by
      rw [div_pow, sub_le_iff_le_add]
      have hden : 0 < (x + 1) ^ 2 * x := by positivity
      rw [← mul_le_mul_iff_of_pos_right hden]
      field_simp
      nlinarith
    rw [hsq] at hge2
    linarith [hge2, h1]
  have hxs_le : x ^ (-s) ≤ 1 / x := by
    calc x ^ (-s) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = 1 / x := by rw [Real.rpow_neg_one, one_div]
  have hxs_nonneg : 0 ≤ x ^ (-s) := (Real.rpow_pos_of_pos hx0 (-s)).le
  rw [hfactor, ← mul_one_sub]
  refine ⟨mul_nonneg hxs_nonneg (sub_nonneg.mpr hle1), ?_⟩
  calc x ^ (-s) * (1 - (x / (x + 1)) ^ s)
      ≤ (1 / x) * (2 / x) := mul_le_mul hxs_le h1sub (sub_nonneg.mpr hle1) (by positivity)
    _ = 2 / x ^ 2 := by ring

 lemma q31 (C : ℝ) :
    Summable (fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr h1
  have h3 := h2.mul_left C
  refine h3.congr fun n ↦ ?_
  push_cast
  ring

 lemma q32 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (q3 p).LFunction 1 =
      ∑' n : ℕ, q25 p (n + 1) *
        (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := q3 p
  have hχ_ne : χ ≠ 1 := q9 p hp4
  have hsum_eq : ∀ s : ℝ, s ∈ Set.Ioo (1 : ℝ) 2 →
      χ.LFunction (s : ℂ) =
        ∑' n : ℕ, q25 p (n + 1) *
          ((((((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s)) : ℝ)) : ℂ) := by
    intro s hs
    have hs1 : 1 < s := hs.1
    have hs2 : s < 2 := hs.2
    have hsC : 1 < ((s : ℂ)).re := by simpa using hs1
    have hLsum : LSeriesSummable (χ ·) (s : ℂ) := ZMod.LSeriesSummable_of_one_lt_re χ hsC
    have hHasSum0 : HasSum (fun n : ℕ ↦ LSeries.term (χ ·) (s : ℂ) n) (χ.LFunction (s : ℂ)) := by
      rw [χ.LFunction_eq_LSeries hsC]
      exact hLsum.hasSum
    have hHasSum1 : HasSum (fun n : ℕ ↦ χ ((n + 1 : ℕ) : ZMod p) * ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ))
        (χ.LFunction (s : ℂ)) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr hHasSum0
      simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at hshift
      refine hshift.congr_fun fun n ↦ ?_
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv]
      congr 1
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [Real.rpow_neg hpos, ofReal_inv, ofReal_cpow hpos]
      push_cast
      rfl
    have htend_lhs := hHasSum1.tendsto_sum_nat
    have htsum_bound : Summable (fun n : ℕ ↦
        q25 p (n + 1) * (((((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) : ℝ)) : ℂ)) := by
      refine Summable.of_norm_bounded (q31 (2 * (p : ℝ))) fun n ↦ ?_
      have hbd := q30 (x := (n : ℝ) + 1) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
        hs1.le hs2.le
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hbd
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbd.1]
      calc ‖q25 p (n + 1)‖ * (((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s))
          ≤ (p : ℝ) * (2 / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul (q28 p hp4 (n + 1)) hbd.2 hbd.1 (Nat.cast_nonneg p)
        _ = 2 * (p : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
    have htend_rhs_sum := htsum_bound.hasSum.tendsto_sum_nat
    have htend_tail : Tendsto (fun N : ℕ ↦ q25 p N * ((((N : ℝ) + 1) ^ (-s) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (p : ℝ) * ((N : ℝ) + 1) ^ (-s)) (fun N ↦ ?_) ?_
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) _).le]
        exact mul_le_mul_of_nonneg_right (q28 p hp4 N)
          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) _).le
      · have h0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-s)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < s)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h0.const_mul (p : ℝ)
    have htend_rhs := htend_tail.add htend_rhs_sum
    rw [zero_add] at htend_rhs
    have hEq_N : ∀ N : ℕ,
        ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod p) * ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) =
          q25 p N * ((((N : ℝ) + 1) ^ (-s) : ℝ) : ℂ) +
            ∑ n ∈ range N, q25 p (n + 1) *
              (((((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) : ℝ)) : ℂ) := by
      intro N
      have hbp := q29 p (fun n ↦ ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ)) N
      refine hbp.trans ?_
      congr 1
      refine sum_congr rfl fun n _ ↦ ?_
      congr 1
      push_cast
      ring_nf
    refine tendsto_nhds_unique htend_lhs ?_
    simpa only [hEq_N] using htend_rhs
  have hcontL : Tendsto (fun s : ℝ ↦ χ.LFunction (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
    have h := (((DirichletCharacter.differentiable_LFunction hχ_ne).continuous.comp
      continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa [Function.comp_def] using h
  have hIoo_mem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT one_lt_two
  have htend_tsum : Tendsto
      (fun s : ℝ ↦ ∑' n : ℕ, q25 p (n + 1) *
        (((((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) : ℝ)) : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, q25 p (n + 1) *
        (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (q31 (2 * (p : ℝ)))
      (fun n ↦ ?_) ?_
    · have h1 : Continuous (fun s : ℝ ↦ ((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s)) := by
        refine (Continuous.rpow continuous_const continuous_neg (fun _ ↦ Or.inl (by positivity))).sub
          (Continuous.rpow continuous_const continuous_neg (fun _ ↦ Or.inl (by positivity)))
      have h2 := (((continuous_ofReal.comp h1).const_mul (q25 p (n + 1))).continuousAt
        (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa [Function.comp_def, Real.rpow_neg_one, one_div] using h2
    · filter_upwards [hIoo_mem] with s hs n
      have hbd := q30 (x := (n : ℝ) + 1) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
        hs.1.le hs.2.le
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hbd
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbd.1]
      calc ‖q25 p (n + 1)‖ * (((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s))
          ≤ (p : ℝ) * (2 / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul (q28 p hp4 (n + 1)) hbd.2 hbd.1 (Nat.cast_nonneg p)
        _ = 2 * (p : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
  refine tendsto_nhds_unique hcontL ?_
  refine htend_tsum.congr' ?_
  filter_upwards [hIoo_mem] with s hs
  exact (hsum_eq s hs).symm

 lemma q33 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' n : ℕ, r ^ (n + 1) / ((n : ℝ) + 1) = -Real.log (1 - r) := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hC := (Complex.hasSum_taylorSeries_neg_log' hnorm).tsum_eq
  have hre := congrArg Complex.re hC
  have hlog : (-Complex.log (1 - (r : ℂ))).re = -Real.log (1 - r) := by
    rw [neg_re, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith : 0 ≤ 1 - r), ofReal_re]
  rw [hlog] at hre
  have hsum_cast : (∑' n : ℕ, (r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) =
      ((∑' n : ℕ, r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rfl
  rw [hsum_cast, ofReal_re] at hre
  exact hre

 lemma q34 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, q3 p ((n + 1 : ℕ) : ZMod p) *
        ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)))
      (𝓝[<] (1 : ℝ)) (𝓝 ((q3 p).LFunction 1)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := q3 p
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hdecomp : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) =
        (∑' n : ℕ, q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
            (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ)) +
          (1 - (r : ℂ)) *
            ∑' n : ℕ, q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_right r |>.congr fun n ↦ (pow_succ r n).symm
    have hs_lhs : Summable (fun n : ℕ ↦
        χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1))) := by
      refine Summable.of_norm_bounded hgeom fun n ↦ ?_
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hden : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      calc ‖χ ((n + 1 : ℕ) : ZMod p)‖ * (r ^ (n + 1) / ‖(n : ℂ) + 1‖)
          ≤ 1 * (r ^ (n + 1) / 1) := by
            gcongr
            · exact χ.norm_le_one _
        _ = r ^ (n + 1) := by ring
    have hs1 : Summable (fun n : ℕ ↦ q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
        (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (q31 (p : ℝ)) fun n ↦ ?_
      have hdiff0 : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg]
        gcongr
        linarith
      have hdiff_le : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp
        nlinarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_real, Real.norm_of_nonneg hdiff0]
      calc ‖q25 p (n + 1)‖ * r ^ (n + 1) *
            (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))
          ≤ (p : ℝ) * 1 * (1 / ((n : ℝ) + 1) ^ 2) := by
            have hrpow : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
            have hA := q28 p hp4 (n + 1)
            have hmul1 : ‖q25 p (n + 1)‖ * r ^ (n + 1) ≤ (p : ℝ) * 1 :=
              mul_le_mul hA hrpow (pow_nonneg hr0.le _) (Nat.cast_nonneg p)
            exact mul_le_mul hmul1 hdiff_le hdiff0 (by positivity)
        _ = (p : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
    have hs2 : Summable (fun n : ℕ ↦
        q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))) := by
      refine Summable.of_norm_bounded (hgeom.mul_left (p : ℝ)) fun n ↦ ?_
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hden : (1 : ℝ) ≤ ‖(n : ℂ) + 2‖ := by
        rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      calc ‖q25 p (n + 1)‖ * (r ^ (n + 1) / ‖(n : ℂ) + 2‖)
          ≤ (p : ℝ) * (r ^ (n + 1) / 1) := by
            gcongr
            · exact q28 p hp4 (n + 1)
        _ = (p : ℝ) * r ^ (n + 1) := by ring
    have hterm_split : ∀ n : ℕ,
        q25 p (n + 1) *
          ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1) - (r : ℂ) ^ (n + 2) / ((n : ℂ) + 2)) =
        q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
          (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) +
        (1 - (r : ℂ)) * (q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))) := by
      intro n
      have h1 : (n : ℂ) + 1 ≠ 0 := by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_ne_zero.mpr (by positivity)
      have h2 : (n : ℂ) + 2 ≠ 0 := by
        rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl]
        exact ofReal_ne_zero.mpr (by positivity)
      push_cast
      rw [pow_succ (r : ℂ) (n + 1)]
      field_simp [h1, h2]
      ring
    have hs_diff : Summable (fun n : ℕ ↦ q25 p (n + 1) *
        ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1) - (r : ℂ) ^ (n + 2) / ((n : ℂ) + 2))) := by
      have := hs1.add (hs2.mul_left (1 - (r : ℂ)))
      exact this.congr fun n ↦ (hterm_split n).symm
    have htsum_diff :
        ∑' n : ℕ, q25 p (n + 1) *
            ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1) - (r : ℂ) ^ (n + 2) / ((n : ℂ) + 2)) =
          (∑' n : ℕ, q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
              (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ)) +
            (1 - (r : ℂ)) *
              ∑' n : ℕ, q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2)) := by
      rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left _)]
      exact tsum_congr hterm_split
    rw [← htsum_diff]
    have htend_tail : Tendsto (fun N : ℕ ↦
        q25 p N * ((r : ℂ) ^ (N + 1) / ((N : ℂ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (p : ℝ) * r ^ (N + 1)) (fun N ↦ ?_) ?_
      · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hden : (1 : ℝ) ≤ ‖(N : ℂ) + 1‖ := by
          rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        calc ‖q25 p N‖ * (r ^ (N + 1) / ‖(N : ℂ) + 1‖)
            ≤ (p : ℝ) * (r ^ (N + 1) / 1) := by
              gcongr
              · exact q28 p hp4 N
          _ = (p : ℝ) * r ^ (N + 1) := by ring
      · have h0 : Tendsto (fun N : ℕ ↦ r ^ (N + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)
        simpa using h0.const_mul (p : ℝ)
    have hEq_N : ∀ N : ℕ,
        ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) =
          q25 p N * ((r : ℂ) ^ (N + 1) / ((N : ℂ) + 1)) +
            ∑ n ∈ range N, q25 p (n + 1) *
              ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1) - (r : ℂ) ^ (n + 2) / ((n : ℂ) + 2)) := by
      intro N
      have hbp := q29 p (fun n ↦ (r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) N
      refine hbp.trans ?_
      congr 1
      refine sum_congr rfl fun n _ ↦ ?_
      congr 1
      push_cast
      ring_nf
    refine tendsto_nhds_unique hs_lhs.hasSum.tendsto_sum_nat ?_
    have hsum_tend := htend_tail.add hs_diff.hasSum.tendsto_sum_nat
    rw [zero_add] at hsum_tend
    simpa only [hEq_N] using hsum_tend
  have htend1 : Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ, q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
        (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
    rw [q32 p hp4]
    refine tendsto_tsum_of_dominated_convergence (q31 (p : ℝ))
      (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun r : ℝ ↦ q25 p (n + 1) * (r : ℂ) ^ (n + 1) *
          (((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ)) := by fun_prop
      have hlim := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using hlim
    · filter_upwards [hIoo_mem] with r hr n
      have hdiff0 : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg]; gcongr; linarith
      have hdiff_le : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp; nlinarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_real, Real.norm_of_nonneg hdiff0]
      calc ‖q25 p (n + 1)‖ * r ^ (n + 1) *
            (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))
          ≤ (p : ℝ) * 1 * (1 / ((n : ℝ) + 1) ^ 2) := by
            have hrpow : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
            have hmul1 : ‖q25 p (n + 1)‖ * r ^ (n + 1) ≤ (p : ℝ) * 1 :=
              mul_le_mul (q28 p hp4 (n + 1)) hrpow (pow_nonneg hr.1.le _)
                (Nat.cast_nonneg p)
            exact mul_le_mul hmul1 hdiff_le hdiff0 (by positivity)
        _ = (p : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
  have htend2 : Tendsto
      (fun r : ℝ ↦ (1 - (r : ℂ)) *
        ∑' n : ℕ, q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (p : ℝ) * ((1 - r) * (-Real.log (1 - r)))) ?_ ?_
    · filter_upwards [hIoo_mem] with r hr
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
        (summable_geometric_of_lt_one hr0.le hr1).mul_right r |>.congr fun n ↦ (pow_succ r n).symm
      have hs_log : Summable (fun n : ℕ ↦ r ^ (n + 1) / ((n : ℝ) + 1)) := by
        refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
        exact div_le_self (pow_nonneg hr0.le _) (by linarith)
      have hs_norm : Summable (fun n : ℕ ↦
          ‖q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (hs_log.mul_left (p : ℝ))
        have hden2 : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          hden2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact q28 p hp4 (n + 1)
        · linarith
      have hnorm1 : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
        have hsub : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖(1 - (r : ℂ)) *
              ∑' n : ℕ, q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))‖
          = (1 - r) *
              ‖∑' n : ℕ, q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))‖ := by
            rw [norm_mul, hnorm1]
        _ ≤ (1 - r) * ∑' n : ℕ,
              ‖q25 p (n + 1) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 2))‖ := by
            gcongr
            exact norm_tsum_le_tsum_norm hs_norm
        _ ≤ (1 - r) * ∑' n : ℕ, (p : ℝ) * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine hs_norm.tsum_le_tsum (fun n ↦ ?_) (hs_log.mul_left (p : ℝ))
            have hden2 : (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              hden2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            gcongr
            · exact q28 p hp4 (n + 1)
            · linarith
        _ = (p : ℝ) * ((1 - r) * (-Real.log (1 - r))) := by
            rw [tsum_mul_left, q33 hr0 hr1]
            ring
    · have hcont : Continuous (fun r : ℝ ↦ (p : ℝ) * (-((1 - r) * Real.log (1 - r)))) :=
        continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
      have hlim := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa [mul_neg] using hlim
  have htend_sum := htend1.add htend2
  rw [add_zero] at htend_sum
  refine htend_sum.congr' ?_
  filter_upwards [hIoo_mem] with r hr
  exact (hdecomp r hr).symm

 lemma q35 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (n : ℕ) :
    gaussSum (q3 p) ZMod.stdAddChar * q3 p (n : ZMod p) =
      ∑ k ∈ Ico 1 p, q3 p (k : ZMod p) * zeta p ^ (k * n) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := q3 p
  have hsum_zmod : ∑ k ∈ Ico 1 p, χ (k : ZMod p) * zeta p ^ (k * n) =
      ∑ k : ZMod p, χ k * ZMod.stdAddChar ((n : ZMod p) * k) := by
    have h0 : ∑ k ∈ range p, χ (k : ZMod p) * zeta p ^ (k * n) =
        ∑ k ∈ Ico 1 p, χ (k : ZMod p) * zeta p ^ (k * n) := by
      have hdecomp : range p = insert 0 (Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hdecomp, Finset.sum_insert (by simp), Nat.cast_zero, MulChar.map_zero, zero_mul, zero_add]
    rw [← h0, ← Fin.sum_univ_eq_sum_range (fun k ↦ χ (k : ZMod p) * zeta p ^ (k * n)) p]
    refine Fintype.sum_equiv (q18 p) _ _ fun k ↦ ?_
    simp only [q18, Equiv.coe_fn_mk]
    congr 1
    rw [q14]
    congr 1
    push_cast
    ring
  rw [hsum_zmod]
  by_cases hn : (n : ZMod p) = 0
  · rw [hn, MulChar.map_zero, mul_zero]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact (q11 p hp4).symm
  · have hu : IsUnit (n : ZMod p) := Ne.isUnit hn
    have hgs := gaussSum_mulShift_eq χ ZMod.stdAddChar hu.unit
    rw [q12 p] at hgs
    have h1 : gaussSum χ (ZMod.stdAddChar.mulShift hu.unit) =
        ∑ k : ZMod p, χ k * ZMod.stdAddChar ((n : ZMod p) * k) := by
      simp only [gaussSum, AddChar.mulShift_apply, hu.unit_spec, mul_comm]
    rw [← h1, hgs, hu.unit_spec, mul_comm]

 lemma q36 (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ∈ Ico 1 p) :
    Complex.log (1 - zeta p ^ k) =
      (Real.log (2 * Real.sin (π * (k : ℝ) / (p : ℝ))) : ℂ) +
        (((π * (k : ℝ) / (p : ℝ) - π / 2 : ℝ)) : ℂ) * I := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [Finset.mem_Ico] at hk
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp : (k : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hk.2
  have hθ_pos : 0 < π * (k : ℝ) / (p : ℝ) := by positivity
  have hθ_lt : π * (k : ℝ) / (p : ℝ) < π := by
    rw [div_lt_iff₀ hp_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < 2 * Real.sin (π * (k : ℝ) / (p : ℝ)) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  set w : ℂ := (Real.log (2 * Real.sin (π * (k : ℝ) / (p : ℝ))) : ℂ) +
    (((π * (k : ℝ) / (p : ℝ) - π / 2 : ℝ)) : ℂ) * I
  have hw_im : w.im = π * (k : ℝ) / (p : ℝ) - π / 2 := by
    simp [w]
  have hw_exp : cexp w = 1 - zeta p ^ k := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hsin_pos, zeta, ← Complex.exp_nat_mul]
    push_cast
    rw [Complex.sin]
    set a : ℂ := ↑π * ↑k / ↑p * I
    have hneg : -(↑π * ↑k / ↑p) * I = -a := by simp [a]
    rw [hneg]
    have h1 : (↑π * ↑k / ↑p - ↑π / 2) * I = a - (↑π / 2 * I) := by simp only [a]; ring
    have h2 : ↑k * (2 * ↑π * I / ↑p) = a + a := by simp only [a]; ring
    have hexp_half : cexp (-(↑π / 2 * I)) = -I := by
      rw [show -(↑π / 2 * I) = (-(π / 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h1, sub_eq_add_neg a, Complex.exp_add, hexp_half, h2, Complex.exp_add]
    have ha_cancel : cexp (-a) * cexp a = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination (-(cexp (-a) - cexp a) * cexp a) * I_sq + ha_cancel
  rw [← hw_exp]
  refine Complex.log_exp ?_ ?_
  · rw [hw_im]; linarith [Real.pi_pos]
  · rw [hw_im]; linarith [Real.pi_pos]

 lemma q37 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (q3 p) ZMod.stdAddChar * (q3 p).LFunction 1 =
      -(I * (π : ℂ) / (p : ℂ)) *
        ∑ k ∈ Ico 1 p, (k : ℂ) * q3 p (k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set χ := q3 p
  set g : ℂ := gaussSum χ ZMod.stdAddChar
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hr_eq : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      g * ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) =
        - ∑ k ∈ Ico 1 p, χ (k : ZMod p) * Complex.log (1 - (r : ℂ) * zeta p ^ k) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hnorm_zeta : ∀ k : ℕ, ‖zeta p ^ k‖ = 1 := by
      intro k
      rw [zeta, ← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑π * I / ↑p) = ((2 * π * k / p : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnorm_rz : ∀ k : ℕ, ‖(r : ℂ) * zeta p ^ k‖ < 1 := by
      intro k
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnorm_zeta, mul_one]
      exact hr1
    have htsum_k : ∀ k : ℕ,
        HasSum (fun n : ℕ ↦ ((r : ℂ) * zeta p ^ k) ^ (n + 1) / ((n : ℂ) + 1))
          (-Complex.log (1 - (r : ℂ) * zeta p ^ k)) :=
      fun k ↦ Complex.hasSum_taylorSeries_neg_log' (hnorm_rz k)
    rw [← tsum_mul_left]
    have hrew : (fun n : ℕ ↦ g * (χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)))) =
        fun n : ℕ ↦ ∑ k ∈ Ico 1 p,
          χ (k : ZMod p) * (((r : ℂ) * zeta p ^ k) ^ (n + 1) / ((n : ℂ) + 1)) := by
      ext n
      rw [← mul_assoc, q35 p hp4 (n + 1), Finset.sum_mul]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← pow_mul]
      ring
    rw [hrew, Summable.tsum_finsetSum (fun k _ ↦ (htsum_k k).summable.mul_left _)]
    simp_rw [tsum_mul_left, (htsum_k _).tsum_eq, mul_neg, Finset.sum_neg_distrib]
  have htend_lhs : Tendsto
      (fun r : ℝ ↦ g * ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod p) * ((r : ℂ) ^ (n + 1) / ((n : ℂ) + 1)))
      (𝓝[<] (1 : ℝ)) (𝓝 (g * χ.LFunction 1)) :=
    (q34 p hp4).const_mul g
  have hslit : ∀ k ∈ Ico 1 p, 1 - zeta p ^ k ∈ Complex.slitPlane := by
    intro k hk
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Finset.mem_Ico] at hk
    have hre : (1 - zeta p ^ k).re = 1 - Real.cos (2 * π * (k : ℝ) / (p : ℝ)) := by
      rw [sub_re, one_re, zeta, ← Complex.exp_nat_mul,
        show (k : ℂ) * (2 * ↑π * I / ↑p) = ((2 * π * k / p : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, add_re, ← ofReal_cos, ← ofReal_sin, ofReal_re, mul_I_re, ofReal_im]
      ring
    rw [hre, sub_pos]
    have hcos_le : Real.cos (2 * π * (k : ℝ) / (p : ℝ)) ≤ 1 := Real.cos_le_one _
    refine lt_of_le_of_ne hcos_le ?_
    intro hcos_eq
    rw [Real.cos_eq_one_iff] at hcos_eq
    rcases hcos_eq with ⟨m, hm⟩
    have hm_eq : (m : ℝ) = (k : ℝ) / (p : ℝ) := by
      have h2pi : (2 : ℝ) * π ≠ 0 := by positivity
      apply mul_left_cancel₀ h2pi
      calc 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) := by ring
        _ = 2 * π * (k : ℝ) / (p : ℝ) := hm
        _ = 2 * π * ((k : ℝ) / (p : ℝ)) := by ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : (0 : ℝ) < (m : ℝ) := by rw [hm_eq]; positivity
    have h1 : (m : ℝ) < 1 := by
      rw [hm_eq, div_lt_one hp_pos]
      exact Nat.cast_lt.mpr hk.2
    have hm0 : 0 < m := by exact_mod_cast h0
    have hm1 : m < 1 := by exact_mod_cast h1
    omega
  have htend_rhs : Tendsto
      (fun r : ℝ ↦ - ∑ k ∈ Ico 1 p, χ (k : ZMod p) * Complex.log (1 - (r : ℂ) * zeta p ^ k))
      (𝓝[<] (1 : ℝ))
      (𝓝 (- ∑ k ∈ Ico 1 p, χ (k : ZMod p) * Complex.log (1 - zeta p ^ k))) := by
    refine Tendsto.neg (tendsto_finsetSum _ fun k hk ↦ ?_)
    refine Tendsto.const_mul _ ?_
    have harg : Tendsto (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * zeta p ^ k)
        (𝓝[<] (1 : ℝ)) (𝓝 (1 - zeta p ^ k)) := by
      have hcont : Continuous (fun r : ℝ ↦ (1 : ℂ) - (r : ℂ) * zeta p ^ k) := by fun_prop
      simpa using hcont.continuousAt (x := (1 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    exact (continuousAt_clog (hslit k hk)).tendsto.comp harg
  have hlog_eq : g * χ.LFunction 1 =
      - ∑ k ∈ Ico 1 p, χ (k : ZMod p) * Complex.log (1 - zeta p ^ k) := by
    refine tendsto_nhds_unique htend_lhs ?_
    refine htend_rhs.congr' ?_
    filter_upwards [hIoo_mem] with r hr
    exact (hr_eq r hr).symm
  rw [hlog_eq]
  have hsplit : ∑ k ∈ Ico 1 p, χ (k : ZMod p) * Complex.log (1 - zeta p ^ k) =
      (∑ k ∈ Ico 1 p, χ (k : ZMod p) *
          (Real.log (2 * Real.sin (π * (k : ℝ) / (p : ℝ))) : ℂ)) +
      (I * (π : ℂ) / (p : ℂ)) * ∑ k ∈ Ico 1 p, (k : ℂ) * χ (k : ZMod p) -
      (I * (π : ℂ) / 2) * ∑ k ∈ Ico 1 p, χ (k : ZMod p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [q36 p hk]
    push_cast
    ring
  have hre_sum : ∑ k ∈ Ico 1 p, χ (k : ZMod p) *
      (Real.log (2 * Real.sin (π * (k : ℝ) / (p : ℝ))) : ℂ) = 0 := by
    set S := ∑ k ∈ Ico 1 p, χ (k : ZMod p) *
      (Real.log (2 * Real.sin (π * (k : ℝ) / (p : ℝ))) : ℂ)
    have hneg : S = -S := by
      rw [← Finset.sum_neg_distrib]
      refine sum_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro b hb
        rw [Finset.mem_Ico] at hb
        exact ⟨p - b, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hchi : χ ((p - k : ℕ) : ZMod p) = -χ (k : ZMod p) := by
          rw [Nat.cast_sub hk.2.le, ZMod.natCast_self, zero_sub]
          exact q10 p hp4 (k : ZMod p)
        have hsin : Real.sin (π * ((p - k : ℕ) : ℝ) / (p : ℝ)) =
            Real.sin (π * (k : ℝ) / (p : ℝ)) := by
          rw [Nat.cast_sub hk.2.le,
            show π * ((p : ℝ) - (k : ℝ)) / (p : ℝ) = π - π * (k : ℝ) / (p : ℝ) by
              field_simp [hp_pos.ne']]
          exact Real.sin_pi_sub _
        rw [hchi, hsin]
        ring
    have h2S : (2 : ℂ) * S = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero
  have hchar_sum : ∑ k ∈ Ico 1 p, χ (k : ZMod p) = 0 := by
    have h0 : ∑ k ∈ range p, χ (k : ZMod p) = ∑ k ∈ Ico 1 p, χ (k : ZMod p) := by
      have hdecomp : range p = insert 0 (Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hdecomp, Finset.sum_insert (by simp), Nat.cast_zero, MulChar.map_zero, zero_add]
    rw [← h0, ← Fin.sum_univ_eq_sum_range (fun k ↦ χ (k : ZMod p)) p]
    have h1 : ∑ k : Fin p, χ (k.val : ZMod p) = ∑ a : ZMod p, χ a :=
      Fintype.sum_equiv (q18 p) _ _ fun _ ↦ rfl
    rw [h1, q11 p hp4]
  rw [hsplit, hre_sum, hchar_sum, zero_add, mul_zero, sub_zero, neg_mul]

/-! ### Pillar 5: Combine everything to prove `mo-515251` -/

 lemma q38 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ k ∈ Ico 1 p, (k : ℤ) * legendreSym p k < 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h1 := q37 p hp4
  rw [q23 p hp4] at h1
  have h2 : (Real.sqrt p : ℂ) * (q3 p).LFunction 1 =
      -((π : ℂ) / (p : ℂ)) * ∑ k ∈ Ico 1 p, (k : ℂ) * q3 p (k : ZMod p) := by
    apply mul_left_cancel₀ I_ne_zero
    calc I * ((Real.sqrt p : ℂ) * (q3 p).LFunction 1)
        = I * (Real.sqrt p : ℂ) * (q3 p).LFunction 1 := by ring
      _ = -(I * (π : ℂ) / (p : ℂ)) *
            ∑ k ∈ Ico 1 p, (k : ℂ) * q3 p (k : ZMod p) := h1
      _ = I * (-((π : ℂ) / (p : ℂ)) *
            ∑ k ∈ Ico 1 p, (k : ℂ) * q3 p (k : ZMod p)) := by ring
  have hsum_cast : ∑ k ∈ Ico 1 p, (k : ℂ) * q3 p (k : ZMod p) =
      (((∑ k ∈ Ico 1 p, (k : ℤ) * legendreSym p k : ℤ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    rw [q5]
  rw [hsum_cast] at h2
  have hLpos := q24 p hp4
  have hre := congrArg Complex.re h2
  have hre_lhs : ((Real.sqrt p : ℂ) * (q3 p).LFunction 1).re =
      Real.sqrt p * ((q3 p).LFunction 1).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have hre_rhs : (-((π : ℂ) / (p : ℂ)) *
      (((∑ k ∈ Ico 1 p, (k : ℤ) * legendreSym p k : ℤ) : ℝ) : ℂ)).re =
      -(π / (p : ℝ)) * ((∑ k ∈ Ico 1 p, (k : ℤ) * legendreSym p k : ℤ) : ℝ) := by
    rw [show -((π : ℂ) / (p : ℂ)) = ((-(π / (p : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_mul, ofReal_re]
  rw [hre_lhs, hre_rhs] at hre
  have hlhs_pos : 0 < Real.sqrt p * ((q3 p).LFunction 1).re :=
    mul_pos (Real.sqrt_pos.mpr hp_pos) hLpos.1
  have hpi_pos : 0 < π / (p : ℝ) := div_pos Real.pi_pos hp_pos
  have hsum_real_neg : ((∑ k ∈ Ico 1 p, (k : ℤ) * legendreSym p k : ℤ) : ℝ) < 0 := by
    nlinarith
  exact_mod_cast hsum_real_neg

theorem main_proof : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((p : ℤ) - 1) * ((p : ℤ) - 5) < 24 * (OMA.S_mo_515251.F p : ℤ) := by
  intro p hp hp4
  have : Fact p.Prime := ⟨hp⟩
  have hid := q2 p hp4
  have hneg := q38 p hp4
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  nlinarith

end Mo515251Proof

theorem OMA.solution : type_of% @OMA.S_mo_515251.main := Mo515251Proof.main_proof

