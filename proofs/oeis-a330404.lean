import OMAStatements.S_oeis_a330404

namespace SmallQuadraticResidue

open Finset OMA.S_oeis_a330404

private theorem shifted_nonsquare {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2)
    {z : ZMod p} (hz : z ≠ 0) : ∃ a : ZMod p, ¬ IsSquare (a ^ 2 - z) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  by_contra! h
  have hs (j : ℕ) : IsSquare (-(j : ZMod p) * z) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp ih
      convert h r using 1
      rw [← hr, Nat.cast_succ]
      ring
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using hodd)
  have H := hs ((-a / z).val)
  rw [ZMod.natCast_zmod_val, neg_div, neg_neg, div_mul_cancel₀ _ hz] at H
  exact ha H

private theorem primorial_base :
    ∀ t : Fin 34, 17 ≤ t.val → (34 * t.val) ^ 2 ≤ primorial t.val := by
  decide +kernel

/-- A quadratic lower bound for the product of the primes below the cutoff. -/
private theorem primorial_lower (t : ℕ) (ht : 17 ≤ t) :
    (34 * t) ^ 2 ≤ primorial t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hsmall : t < 34
    · exact primorial_base ⟨t, hsmall⟩ ht
    · let m := t / 2
      have hm : 17 ≤ m := by dsimp [m]; omega
      have hmt : m < t := by dsimp [m]; omega
      have hm2 : 2 * m ≤ t := by dsimp [m]; omega
      have hm3 : t ≤ 3 * m := by dsimp [m]; omega
      obtain ⟨q, hq, hmq, hq2⟩ := Nat.bertrand m (by omega)
      have hd := primorial_dvd_primorial hmt.le
      have hqdiv := hq.dvd_primorial_iff.mpr (hq2.trans hm2)
      have hcop : q.Coprime (primorial m) :=
        hq.coprime_iff_not_dvd.mpr (mt hq.dvd_primorial_iff.mp (not_le_of_gt hmq))
      have hp : primorial m * q ≤ primorial t :=
        Nat.le_of_dvd (primorial_pos t) (hcop.symm.mul_dvd_of_dvd_of_dvd hd hqdiv)
      calc
        (34 * t) ^ 2 ≤ (34 * (3 * m)) ^ 2 := by
          gcongr
        _ = (34 * m) ^ 2 * 9 := by ring
        _ ≤ primorial m * q := Nat.mul_le_mul (ih m hmt hm) (by omega)
        _ ≤ primorial t := hp

private theorem exists_small_prime (n : ℕ) (hn : 127449 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 21 * p ≤ n.sqrt ∧ ¬ p ∣ n := by
  let t := n.sqrt / 21
  have ht : 17 ≤ t := by
    by_contra! h
    have hs : n.sqrt < 357 := by dsimp [t] at h; omega
    have hbad := Nat.sqrt_lt'.mp hs
    omega
  have hbound : n.sqrt + 1 ≤ 23 * t := by
    dsimp [t] at *
    omega
  have hupper : 2 * n < (34 * t) ^ 2 := by
    calc
      2 * n < 2 * (n.sqrt + 1) ^ 2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt n) (by decide)
      _ ≤ 2 * (23 * t) ^ 2 := by gcongr
      _ < (34 * t) ^ 2 := by
        have hmul : 0 < t ^ 2 := by positivity
        rw [mul_pow, mul_pow, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by decide) hmul
  by_contra! h
  have hsub : (primorial t).primeFactors ⊆ (2 * n).primeFactors := by
    rw [primeFactors_primorial]
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    refine hprime.mem_primeFactors ?_ (by omega)
    by_cases h2 : p = 2
    · subst p
      exact Nat.dvd_mul_right 2 n
    · exact dvd_mul_of_dvd_right (h p hprime h2 (by dsimp [t] at hle; omega)) 2
  have hd := (Nat.prod_primeFactors_dvd_iff (by omega : 2 * n ≠ 0)).mpr hsub
  rw [primeFactors_primorial, ← primorial_eq_prod_primesLE] at hd
  exact (not_le_of_gt hupper) ((primorial_lower t ht).trans (Nat.le_of_dvd (by omega) hd))

theorem large_witness (n : ℕ) (hn : 127449 ≤ n) :
    ∃ x k : ℕ, 10 * k < n ∧ ¬ IsSquare k ∧ x ^ 2 ≡ k [MOD n] := by
  obtain ⟨p, hp, hodd, hsmall, hndvd⟩ := exists_small_prime n hn
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hne : (n : ZMod p) ≠ 0 := by
    intro h
    have H := congrArg ZMod.val h
    simp only [ZMod.val_natCast, ZMod.val_zero] at H
    exact hndvd (Nat.dvd_of_mod_eq_zero H)
  obtain ⟨a, ha⟩ := shifted_nonsquare hodd hne
  let s := n.sqrt
  let x := s + 1 + (a - ((s + 1 : ℕ) : ZMod p)).val
  have hx : (x : ZMod p) = a := by
    dsimp [x]
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have hval := ZMod.val_lt (a - ((s + 1 : ℕ) : ZMod p))
  have hxs : x ≤ s + p := by dsimp [x]; omega
  have hxn : n ≤ x ^ 2 := by
    have hbase : n < (s + 1) ^ 2 := by simpa [s, pow_two] using Nat.lt_succ_sqrt n
    have hsq : (s + 1) ^ 2 ≤ x ^ 2 := by
      gcongr
      dsimp [x]
      omega
    omega
  let k := x ^ 2 - n
  have hk : k + n = x ^ 2 := Nat.sub_add_cancel hxn
  have hkn : 10 * k < n := by
    have hs := Nat.sqrt_le' n
    have hp' := hp.pos
    have hsp : 21 * p ≤ s := hsmall
    have hsq : x ^ 2 ≤ (s + p) ^ 2 := by gcongr
    have hleft := Nat.mul_le_mul_left s hsp
    have hright := Nat.mul_lt_mul_of_pos_right (show 10 * p < s by omega) hp'
    change s ^ 2 ≤ n at hs
    nlinarith
  refine ⟨x, k, hkn, ?_, ?_⟩
  · intro h
    have h' := h.map (Nat.castRingHom (ZMod p))
    exact ha (by simpa [k, Nat.cast_sub hxn, hx] using h')
  · rw [← hk]
    simp [Nat.ModEq]

/-- The candidate is a nonsquare residue strictly below the relevant threshold. -/
private def acceptable (n scale x : ℕ) : Bool :=
  let r := x ^ 2 % n
  decide (scale * r < n ∧ r.sqrt ^ 2 ≠ r)

private theorem acceptable_spec {n scale x : ℕ} (hx : acceptable n scale x = true) :
    ∃ r : ℕ, scale * r < n ∧ ¬ IsSquare r ∧ x ^ 2 ≡ r [MOD n] := by
  dsimp [acceptable] at hx
  obtain ⟨hscale, hnon⟩ := of_decide_eq_true hx
  refine ⟨x ^ 2 % n, hscale, ?_, ?_⟩
  · rw [isSquare_iff_exists_sq]
    rintro ⟨y, hy⟩
    apply hnon
    rw [hy]
    simp only [pow_two, Nat.sqrt_eq]
  · simp [Nat.ModEq]

private def nearWitness (n scale : ℕ) : Bool :=
  ([n.sqrt + 1, n.sqrt + 2, n.sqrt + 3, n.sqrt + 4, n.sqrt + 5, n.sqrt + 6, n.sqrt + 7] ++
   [27, 31, 35, 39, 40, 41, 42, 45, 46, 48, 49, 55, 56, 65, 71, 73, 90, 127, 140, 147]).any
   (acceptable n scale)

private theorem nearWitness_spec {n scale : ℕ} (h : nearWitness n scale = true) :
    ∃ x r : ℕ, scale * r < n ∧ ¬ IsSquare r ∧ x ^ 2 ≡ r [MOD n] := by
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨r, hr, hns, hmod⟩ := acceptable_spec hx
  exact ⟨x, r, hr, hns, hmod⟩

private def relevantScale (n : ℕ) : ℕ :=
  if 1440 < n then 10 else if 1008 < n then 9 else if 720 < n then 8 else
    if 288 < n then 4 else if 240 < n then 3 else if 48 < n then 2 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_cert :
    ∀ i : Fin 1664, nearWitness (i.val + 17) (relevantScale (i.val + 17)) = true := by
  decide +kernel

-- Once n is large enough, the first square above n gives a sufficiently small
-- residue. A search is necessary only when that residue is itself a square.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem square_cert :
    ∀ s : Fin 357, ∀ y : Fin 27, 41 ≤ s.val →
      let n := (s.val + 1) ^ 2 - y.val ^ 2
      n.sqrt = s.val → nearWitness n 10 = true := by
  decide +kernel

theorem middle_witness (n : ℕ) (hn : 1681 ≤ n) (hmax : n < 127449) :
    ∃ x k : ℕ, 10 * k < n ∧ ¬ IsSquare k ∧ x ^ 2 ≡ k [MOD n] := by
  let s := n.sqrt
  have hs : 41 ≤ s := by
    by_contra! h
    have hbad := Nat.sqrt_lt'.mp h
    omega
  have hsmax : s < 357 := Nat.sqrt_lt'.mpr (by exact hmax)
  have hlow : s ^ 2 ≤ n := Nat.sqrt_le' n
  have hhigh : n < (s + 1) ^ 2 := by simpa [s, pow_two] using Nat.lt_succ_sqrt n
  let r := (s + 1) ^ 2 - n
  have hr : r + n = (s + 1) ^ 2 := Nat.sub_add_cancel hhigh.le
  have hsmall : 10 * r < n := by
    have hsquare := Nat.mul_le_mul_right s hs
    nlinarith
  by_cases h : IsSquare r
  · obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq r).mp h
    have hylt : y < 27 := by
      by_contra! hge
      have hyy := Nat.pow_le_pow_left hge 2
      nlinarith
    have hnform : (s + 1) ^ 2 - y ^ 2 = n := by omega
    have hh := square_cert ⟨s, hsmax⟩ ⟨y, hylt⟩ hs
    dsimp at hh
    rw [hnform] at hh
    exact nearWitness_spec (hh rfl)
  · refine ⟨s + 1, r, hsmall, h, ?_⟩
    rw [← hr]
    simp [Nat.ModEq]

private theorem relevantScale_ge {i : Fin 10} {n : ℕ} (h : lastTerm i < n) :
    i.val + 1 ≤ relevantScale n := by
  fin_cases i <;> norm_num [lastTerm, relevantScale] at * <;> split_ifs <;> omega

private theorem below_record {i : Fin 10} {n : ℕ} (h : lastTerm i < n) :
    (i.val + 1) * a n < n := by
  have hi : i.val + 1 ≤ 10 := i.isLt
  have h16 : 16 ≤ lastTerm i := by fin_cases i <;> decide
  suffices ∃ x r : ℕ, (i.val + 1) * r < n ∧ ¬ IsSquare r ∧ x ^ 2 ≡ r [MOD n] by
    obtain ⟨x, r, hr, hns, hx⟩ := this
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sInf_le ⟨hns, x, hx⟩)) hr
  by_cases hsmall : n < 1681
  · have hidx : n - 17 < 1664 := by omega
    have hs := small_cert ⟨n - 17, hidx⟩
    change nearWitness (n - 17 + 17) (relevantScale (n - 17 + 17)) = true at hs
    rw [Nat.sub_add_cancel (by omega : 17 ≤ n)] at hs
    obtain ⟨x, r, hr, hns, hx⟩ := nearWitness_spec hs
    exact ⟨x, r, lt_of_le_of_lt (Nat.mul_le_mul_right _ (relevantScale_ge h)) hr, hns, hx⟩
  · have H := if hlarge : 127449 ≤ n then large_witness n hlarge
      else middle_witness n (by omega) (by omega)
    obtain ⟨x, r, hr, hns, hx⟩ := H
    exact ⟨x, r, lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) hr, hns, hx⟩

private def witnessValue : Fin 10 → ℕ := ![17, 33, 84, 73, 145, 145, 145, 145, 112, 145]
private def witnessRoot : Fin 10 → ℕ := ![1, 9, 18, 19, 55, 55, 55, 55, 56, 55]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem record_cert :
    ∀ i : Fin 10,
      let n := lastTerm i
      let r := witnessValue i
      1 ≤ n ∧ r.sqrt ^ 2 ≠ r ∧ witnessRoot i ^ 2 ≡ r [MOD n] ∧
        (List.range n).all (fun x => !acceptable n (i.val + 1) x) = true := by
  decide +kernel

private theorem record_member (i : Fin 10) :
    1 ≤ lastTerm i ∧ lastTerm i ≤ (i.val + 1) * a (lastTerm i) := by
  let n := lastTerm i
  let r := witnessValue i
  obtain ⟨hn, hr, hx, hall⟩ := record_cert i
  have hr' : ¬ IsSquare r := by
    rw [isSquare_iff_exists_sq]
    rintro ⟨y, hy⟩
    apply hr
    change r.sqrt ^ 2 = r
    rw [hy]
    simp only [pow_two, Nat.sqrt_eq]
  refine ⟨hn, ?_⟩
  change n ≤ (i.val + 1) * a n
  by_contra! hlt
  have hmem := Nat.sInf_mem (s := {k : ℕ | ¬ IsSquare k ∧ ∃ x : ℕ, x ^ 2 ≡ k [MOD n]})
    ⟨r, hr', witnessRoot i, hx⟩
  change ¬ IsSquare (a n) ∧ ∃ x : ℕ, x ^ 2 ≡ a n [MOD n] at hmem
  obtain ⟨hq, x, hmod⟩ := hmem
  have hqlt : a n < n := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right (a n) (Nat.succ_pos i.val)) hlt
  have hres : (x % n) ^ 2 % n = a n := by
    simpa only [Nat.ModEq, Nat.pow_mod x 2 n, Nat.mod_eq_of_lt hqlt] using hmod
  have hg : acceptable n (i.val + 1) (x % n) = true := by
    unfold acceptable
    rw [hres]
    refine decide_eq_true ⟨hlt, ?_⟩
    intro he
    exact hq ((isSquare_iff_exists_sq _).mpr ⟨_, he.symm⟩)
  have hbad := List.all_eq_true.mp hall (x % n) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  change (!acceptable n (i.val + 1) (x % n)) = true at hbad
  simp [hg] at hbad

theorem solution : type_of% @OMA.S_oeis_a330404.main := by
  intro i
  refine ⟨record_member i, ?_⟩
  intro n hn
  by_contra! h
  exact (not_le_of_gt (below_record h)) hn.2

end SmallQuadraticResidue

theorem OMA.solution : type_of% @OMA.S_oeis_a330404.main := SmallQuadraticResidue.solution
