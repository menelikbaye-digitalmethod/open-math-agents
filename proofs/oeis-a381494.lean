import OMAStatements.S_oeis_a381494
import Mathlib

namespace OMA.A381494P

open Polynomial OMA.S_oeis_a381494

/-- d divides 7^n - 1 and no 7^k - 1 with 0 < k < n. -/
def P (d n : ℕ) : Prop := d ∣ 7 ^ n - 1 ∧ ∀ k, 0 < k → k < n → ¬ d ∣ 7 ^ k - 1

theorem sInf_eq_of_dom {S T : Set ℕ} (h1 : ∀ x ∈ S, ∃ y ∈ T, y ≤ x)
    (h2 : ∀ y ∈ T, ∃ x ∈ S, x ≤ y) : sInf S = sInf T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hT : T = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      obtain ⟨x, hx, _⟩ := h2 y hy
      rw [hS] at hx
      exact hx
    rw [hS, hT]
  · have hT : T.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy, _⟩ := h1 x hx
      exact ⟨y, hy⟩
    apply le_antisymm
    · obtain ⟨x, hx, hxy⟩ := h2 _ (Nat.sInf_mem hT)
      exact (Nat.sInf_le hx).trans hxy
    · obtain ⟨y, hy, hyx⟩ := h1 _ (Nat.sInf_mem hS)
      exact (Nat.sInf_le hy).trans hyx

theorem digit_succ (d k : ℕ) (hd : 0 < d) : digit d (k + 1) = 7 * (7 ^ k % d) / d := by
  unfold digit
  have h : 7 ^ (k + 1) = 7 * (7 ^ k % d) + d * (7 * (7 ^ k / d)) := by
    have := Nat.mod_add_div (7 ^ k) d
    rw [pow_succ]
    nlinarith
  rw [h, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (7 ^ k) hd; nlinarith))

theorem rem_succ (d k : ℕ) (hd : 0 < d) :
    7 * (7 ^ k % d) = d * digit d (k + 1) + 7 ^ (k + 1) % d := by
  rw [digit_succ d k hd]
  have : 7 ^ (k + 1) % d = 7 * (7 ^ k % d) % d := by
    rw [pow_succ, Nat.mul_comm, Nat.mul_mod_mod]
  rw [this]
  exact (Nat.div_add_mod _ d).symm

theorem growth (u : ℕ → ℤ) (d : ℕ) (h1 : ∀ j, u (j + 1) = 7 * u j) (h2 : ∀ j, |u j| < d) :
    u 0 = 0 := by
  by_contra h0
  have h3 : ∀ j, u j = 7 ^ j * u 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [h1, ih]; ring
  have h4 := h2 d
  rw [h3, abs_mul, abs_pow] at h4
  have h5 : (1 : ℤ) ≤ |u 0| := Int.one_le_abs h0
  have h6 : (d : ℤ) < 7 ^ d := by exact_mod_cast (Nat.lt_pow_self (by norm_num) : d < 7 ^ d)
  have h7 : |(7 : ℤ)| = 7 := by norm_num
  rw [h7] at h4
  nlinarith [pow_pos (show (0 : ℤ) < 7 by norm_num) d]

theorem abs_sub_lt (a b d : ℕ) (ha : a < d) (hb : b < d) : |(a : ℤ) - b| < d := by
  rw [abs_lt]
  constructor <;> omega

theorem step (A B A' B' D d : ℕ) (e1 : 7 * A = d * D + A') (e2 : 7 * B = d * D + B') :
    (A' : ℤ) - B' = 7 * ((A : ℤ) - B) := by
  zify at e1 e2
  linarith

theorem periodic_iff (d p : ℕ) (hd : 0 < d) :
    (∃ N, ∀ k, N ≤ k → digit d (k + p) = digit d k) ↔ ∃ N, d ∣ 7 ^ N * (7 ^ p - 1) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have key : 7 ^ (N + p) % d = 7 ^ N % d := by
      have := growth (fun j => ((7 ^ (N + p + j) % d : ℕ) : ℤ) - ((7 ^ (N + j) % d : ℕ) : ℤ)) d
        ?_ ?_
      · have t : ((7 ^ (N + p + 0) % d : ℕ) : ℤ) - ((7 ^ (N + 0) % d : ℕ) : ℤ) = 0 := this
        rw [sub_eq_zero] at t
        exact Int.ofNat.inj t
      · intro j
        have e1 := rem_succ d (N + p + j) hd
        have e2 := rem_succ d (N + j) hd
        have e3 := hN (N + j + 1) (by omega)
        rw [show N + j + 1 + p = N + p + j + 1 by ring] at e3
        rw [e3] at e1
        exact step _ _ _ _ _ _ e1 e2
      · intro j
        exact abs_sub_lt _ _ _ (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
    have e : 7 ^ N * (7 ^ p - 1) = 7 ^ (N + p) - 7 ^ N := by
      rw [Nat.mul_sub, mul_one, pow_add]
    rw [e]
    exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num) (by omega))).mp key.symm
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : N ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [show N + m + 1 + p = (N + m + p) + 1 by ring, digit_succ _ _ hd, digit_succ _ _ hd]
    have : 7 ^ (N + m + p) % d = 7 ^ (N + m) % d := by
      have h : d ∣ 7 ^ (N + m + p) - 7 ^ (N + m) := by
        have e : 7 ^ (N + m + p) - 7 ^ (N + m) = 7 ^ m * (7 ^ N * (7 ^ p - 1)) := by
          rw [Nat.mul_sub, Nat.mul_sub]
          congr 1 <;> ring
        rw [e]
        exact Dvd.dvd.mul_left hN _
      exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num) (by omega))).mpr h).symm
    rw [this]

theorem terminates_iff (d : ℕ) (hd : 0 < d) : Terminates d ↔ ∃ N, d ∣ 7 ^ N := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have := growth (fun j => ((7 ^ (N + j) % d : ℕ) : ℤ)) d ?_ ?_
    · have t : ((7 ^ (N + 0) % d : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := this
      exact Nat.dvd_of_mod_eq_zero (Int.ofNat.inj t)
    · intro j
      have e1 := rem_succ d (N + j) hd
      rw [hN (N + j + 1) (by omega), mul_zero, zero_add] at e1
      show ((7 ^ (N + (j + 1)) % d : ℕ) : ℤ) = 7 * ((7 ^ (N + j) % d : ℕ) : ℤ)
      rw [show N + (j + 1) = N + j + 1 by ring, ← e1]
      push_cast
      ring
    · intro j
      have := abs_sub_lt (7 ^ (N + j) % d) 0 d (Nat.mod_lt _ hd) hd
      simpa using this
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [digit_succ _ _ hd, Nat.mod_eq_zero_of_dvd (hN.trans (pow_dvd_pow 7 (by omega)))]
    simp

theorem cop7 (y N : ℕ) (h7 : ¬ 7 ∣ y) : Nat.Coprime y (7 ^ N) :=
  (((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr h7).symm).pow_right N

theorem period_eq (d a y : ℕ) (hd0 : 0 < d) (hd : d = 7 ^ a * y) (h7 : ¬ 7 ∣ y) :
    period d = if y = 1 then 0 else sInf {p | 0 < p ∧ y ∣ 7 ^ p - 1} := by
  unfold period
  have hyd : y ∣ d := Dvd.intro_left _ hd.symm
  have hT : Terminates d ↔ y = 1 := by
    rw [terminates_iff d hd0]
    constructor
    · rintro ⟨N, hN⟩
      exact (cop7 y N h7).eq_one_of_dvd (hyd.trans hN)
    · intro h1
      exact ⟨a, by rw [hd, h1, mul_one]⟩
  have hS : {p | 0 < p ∧ ∃ N, ∀ k, N ≤ k → digit d (k + p) = digit d k}
      = {p | 0 < p ∧ y ∣ 7 ^ p - 1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [periodic_iff d p hd0]
    constructor
    · rintro ⟨hp, N, hN⟩
      exact ⟨hp, (cop7 y N h7).dvd_of_dvd_mul_left (hyd.trans hN)⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, a, by rw [hd]; exact Nat.mul_dvd_mul_left _ h⟩
  rw [hS]
  by_cases h1 : y = 1
  · rw [if_pos (hT.mpr h1), if_pos h1]
  · rw [if_neg (mt hT.mp h1), if_neg h1]

theorem sInf_P (y n : ℕ) (hn : 2 ≤ n) : sInf {p | 0 < p ∧ y ∣ 7 ^ p - 1} = n ↔ P y n := by
  constructor
  · intro h
    have hne : {p | 0 < p ∧ y ∣ 7 ^ p - 1}.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    refine ⟨hmem.2, fun k hk hkn hdiv => ?_⟩
    have := Nat.sInf_le (s := {p | 0 < p ∧ y ∣ 7 ^ p - 1}) ⟨hk, hdiv⟩
    omega
  · intro hP
    have hin : n ∈ {p | 0 < p ∧ y ∣ 7 ^ p - 1} := ⟨by omega, hP.1⟩
    apply le_antisymm (Nat.sInf_le hin)
    by_contra hlt
    have hlt := not_le.mp hlt
    have hmem := Nat.sInf_mem ⟨n, hin⟩
    exact hP.2 _ hmem.1 hlt hmem.2

theorem P_basic (y n : ℕ) (hn : 2 ≤ n) (hP : P y n) : 0 < y ∧ ¬ 7 ∣ y ∧ y ≠ 1 := by
  have hpow : 1 ≤ 7 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have h71 : 1 < 7 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  refine ⟨Nat.pos_of_dvd_of_pos hP.1 (by omega), ?_, ?_⟩
  · intro h
    have h1 : 7 ∣ 7 ^ n - 1 := h.trans hP.1
    have h2 : 7 ∣ (7 ^ n - 1) + 1 := by
      rw [Nat.sub_add_cancel hpow]
      exact dvd_pow_self 7 (by omega)
    have h3 : 7 ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  · intro h
    exact hP.2 1 (by norm_num) (by omega) (by rw [h]; exact one_dvd _)

theorem sideA1 (n : ℕ) (hn : 2 ≤ n) (y : ℕ) (hy : P y n) : 0 < y ∧ period y = n := by
  obtain ⟨h0, h7, h1⟩ := P_basic y n hn hy
  refine ⟨h0, ?_⟩
  rw [period_eq y 0 y h0 (by simp) h7, if_neg h1]
  exact (sInf_P y n hn).mpr hy

theorem sideA2 (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : 0 < d) (h : period d = n) :
    ∃ y, P y n ∧ y ≤ d := by
  obtain ⟨a, y, h7, hdy⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 7 (by norm_num)
  rw [period_eq d a y hd hdy h7] at h
  by_cases h1 : y = 1
  · rw [if_pos h1] at h
    omega
  · rw [if_neg h1] at h
    exact ⟨y, (sInf_P y n hn).mp h, Nat.le_of_dvd hd (Dvd.intro_left _ hdy.symm)⟩

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem dvd_frob_iff {f : (ZMod 7)[X]} (hf : Irreducible f) (k : ℕ) :
    f.natDegree ∣ k ↔ f ∣ X ^ 7 ^ k - X := by
  have := hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)
  rwa [Nat.card_zmod] at this

theorem frob_factor (m : ℕ) (hm : 0 < m) :
    (X ^ m - X : (ZMod 7)[X]) = X * (X ^ (m - 1) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pow_succ]
  ring

theorem dvd_pow_sub_one_iff {f : (ZMod 7)[X]} (hf : Irreducible f) (k : ℕ)
    (hX : ¬ f ∣ X) : f.natDegree ∣ k ↔ f ∣ X ^ (7 ^ k - 1) - 1 := by
  rw [dvd_frob_iff hf, frob_factor _ (by positivity)]
  constructor
  · intro h
    exact (hf.prime.dvd_or_dvd h).resolve_left hX
  · intro h
    exact h.mul_left _

theorem dvd_iff_pow_root {f : (ZMod 7)[X]} (m : ℕ) :
    f ∣ X ^ m - 1 ↔ (AdjoinRoot.root f) ^ m = 1 := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]

theorem polyOrder_dvd {f : (ZMod 7)[X]} (e : ℕ) (he : 0 < e) (hfe : f ∣ X ^ e - 1) :
    ∀ m, f ∣ X ^ m - 1 ↔ polyOrder f ∣ m := by
  have hne : {e | 0 < e ∧ f ∣ X ^ e - 1}.Nonempty := ⟨e, he, hfe⟩
  have hmem := Nat.sInf_mem hne
  have hpos : 0 < polyOrder f := hmem.1
  have hord : polyOrder f = orderOf (AdjoinRoot.root f) := by
    have h1 : (AdjoinRoot.root f) ^ (polyOrder f) = 1 := (dvd_iff_pow_root _).mp hmem.2
    have h2 := orderOf_dvd_of_pow_eq_one h1
    have h3 : 0 < orderOf (AdjoinRoot.root f) := Nat.pos_of_dvd_of_pos h2 hpos
    have h4 : polyOrder f ≤ orderOf (AdjoinRoot.root f) :=
      Nat.sInf_le ⟨h3, (dvd_iff_pow_root _).mpr (pow_orderOf_eq_one _)⟩
    exact le_antisymm h4 (Nat.le_of_dvd hpos h2)
  intro m
  rw [dvd_iff_pow_root, hord, orderOf_dvd_iff_pow_eq_one]

theorem sideB1 (n : ℕ) (hn : 2 ≤ n) (f : (ZMod 7)[X]) (hf : Irreducible f)
    (hdeg : f.natDegree = n) : P (polyOrder f) n := by
  have hX : ¬ f ∣ X := by
    intro h
    have := natDegree_le_of_dvd h X_ne_zero
    rw [natDegree_X] at this
    omega
  have h0 : f ∣ X ^ (7 ^ n - 1) - 1 := (dvd_pow_sub_one_iff hf n hX).mp (by rw [hdeg])
  have hall := polyOrder_dvd (7 ^ n - 1)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by norm_num))) h0
  refine ⟨(hall _).mp h0, fun k hk hkn hdiv => ?_⟩
  have h1 : f ∣ X ^ (7 ^ k - 1) - 1 := (hall _).mpr hdiv
  have h2 : f.natDegree ∣ k := (dvd_pow_sub_one_iff hf k hX).mpr h1
  rw [hdeg] at h2
  have := Nat.le_of_dvd hk h2
  omega

theorem upow (y m : ℕ) (h : Nat.Coprime m y) (k : ℕ) :
    (ZMod.unitOfCoprime m h) ^ k = 1 ↔ y ∣ m ^ k - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hy : y = 1 := by simpa using h
    subst hy
    simp [Subsingleton.elim (ZMod.unitOfCoprime 0 h ^ k) 1]
  rw [← Units.val_inj, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
    ← Nat.cast_pow, ← Nat.cast_one (R := ZMod y), ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hm)]

theorem sideB2 (n : ℕ) (hn : 2 ≤ n) (y : ℕ) (hP : P y n) :
    ∃ f : (ZMod 7)[X], Irreducible f ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 ∧ polyOrder f ≤ y := by
  obtain ⟨h0, h7, h1⟩ := P_basic y n hn hP
  have hcop : Nat.Coprime 7 y := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have hnu : ¬ IsUnit (cyclotomic y (ZMod 7)) := by
    apply not_isUnit_of_natDegree_pos
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.mpr h0
  obtain ⟨f, hf, hfc⟩ := WfDvdMonoid.exists_irreducible_factor hnu (cyclotomic_ne_zero y _)
  have hfy : f ∣ X ^ y - 1 := hfc.trans (cyclotomic.dvd_X_pow_sub_one y _)
  have hdeg := natDegree_of_dvd_cyclotomic_of_irreducible (K := ZMod 7) (p := 7) (f := 1)
    (by rw [ZMod.card, pow_one]) hcop hfc hf
  refine ⟨f, hf, ?_, ?_, Nat.sInf_le ⟨h0, hfy⟩⟩
  · rw [hdeg, orderOf_eq_iff (by omega)]
    refine ⟨?_, fun m hm hm0 => ?_⟩
    · rw [upow, pow_one]
      exact hP.1
    · rw [Ne, upow, pow_one]
      exact hP.2 m hm0 hm
  · intro hc
    have hXf : (X : (ZMod 7)[X]) ∣ X ^ y - 1 := (X_dvd_iff.mpr hc).trans hfy
    have := X_dvd_iff.mp hXf
    simp [coeff_X_pow, h0.ne] at this

end OMA.A381494P

theorem OMA.solution : type_of% @OMA.S_oeis_a381494.main := by
  intro n hn
  have hA : OMA.S_oeis_a381494.a n = sInf {y | OMA.A381494P.P y n} := by
    apply OMA.A381494P.sInf_eq_of_dom
    · rintro d ⟨hd, hp⟩
      obtain ⟨y, hy, hle⟩ := OMA.A381494P.sideA2 n hn d hd hp
      exact ⟨y, hy, hle⟩
    · intro y hy
      exact ⟨y, OMA.A381494P.sideA1 n hn y hy, le_rfl⟩
  have hB : OMA.S_oeis_a381494.b n = sInf {y | OMA.A381494P.P y n} := by
    apply OMA.A381494P.sInf_eq_of_dom
    · rintro e ⟨f, hf, hdeg, -, rfl⟩
      exact ⟨_, OMA.A381494P.sideB1 n hn f hf hdeg, le_rfl⟩
    · intro y hy
      obtain ⟨f, h1, h2, h3, h4⟩ := OMA.A381494P.sideB2 n hn y hy
      exact ⟨_, ⟨f, h1, h2, h3, rfl⟩, h4⟩
  rw [hA, hB]
