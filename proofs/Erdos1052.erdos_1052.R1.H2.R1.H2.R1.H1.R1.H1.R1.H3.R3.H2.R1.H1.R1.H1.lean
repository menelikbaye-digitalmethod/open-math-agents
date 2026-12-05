import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1

/-! Sharp rank-eight inequality for unitary-abundant integers via telescoping
chain potentials and pure-rational linear duality. -/

namespace FalkH1

open Finset

private def SCALE : ℕ := 1000000000000
private lemma prime_19 : Nat.Prime 19 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num
private lemma prime_223 : Nat.Prime 223 := by norm_num
private lemma prime_991 : Nat.Prime 991 := by norm_num
private lemma prime_1783 : Nat.Prime 1783 := by norm_num
private lemma prime_6841 : Nat.Prime 6841 := by norm_num
private lemma nat_cast_le_ofNat {a n : ℕ} [n.AtLeastTwo] (h : a ≤ n) : (a : ℚ) ≤ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat]; exact Nat.cast_le.mpr h

private def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma le_cdiv_div {a b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ (cdiv a b : ℚ) := by
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb0]
  have hnat : a ≤ cdiv a b * b := by
    dsimp only [cdiv]
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := mul_comm _ _
    omega
  exact_mod_cast hnat

private lemma cdiv_le_of_mul_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) : cdiv a b ≤ c := by
  dsimp only [cdiv]
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  have hmul : b * c = c * b := mul_comm b c
  omega

private def modPow (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m =>
    let e' := e + 1
    let h := modPow b (e' / 2) m
    let sq := (h * h) % m
    if e' % 2 = 1 then (sq * b) % m else sq
termination_by e _ => e

private lemma modPow_eq (b e m : ℕ) : modPow b e m = b ^ e % m := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      unfold modPow
      dsimp only
      rw [ih ((k + 1) / 2) hlt]
      have hsq : b ^ ((k + 1) / 2) % m * (b ^ ((k + 1) / 2) % m) % m = b ^ (2 * ((k + 1) / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      split_ifs with hodd
      · rw [Nat.mod_mul_mod, ← pow_succ]
        congr 1; congr 1; omega
      · congr 1; congr 1; omega

private def fermatValid (p : ℕ) : Bool :=
  decide (1899 ≤ p) &&
  (p % 2 != 0) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) &&
  (p % 11 != 0) && (p % 13 != 0) && (p % 17 != 0) && (p % 19 != 0) &&
  (p % 23 != 0) && (p % 29 != 0) && (p % 31 != 0) && (p % 37 != 0) &&
  ((p + 1) % 3 != 0) && ((p + 1) % 5 != 0) && ((p + 1) % 7 != 0) &&
  ((p + 1) % 31 != 0) && ((p + 1) % 223 != 0) &&
  (modPow 2 (p - 1) p == 1) && (modPow 3 (p - 1) p == 1)

private def isCandZ (z : ℕ) : Bool :=
  (z % 6 == 1) && (z % 5 != 0) && (z % 7 != 0) &&
  (z % 11 != 0) && (z % 13 != 0) && (z % 17 != 0) && (z % 19 != 0) &&
  (z % 23 != 0) && (z % 29 != 0) && (z % 31 != 0) && (z % 37 != 0) &&
  (modPow 2 (z - 1) z == 1) && (modPow 3 (z - 1) z == 1)

private lemma prime_modPow_eq_one {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    modPow a (p - 1) p = 1 := by
  rw [modPow_eq]
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; exact hflt
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast

private lemma prime_ge_1899_no_small_dvd {p q : ℕ} (hp : p.Prime) (hge : 1899 ≤ p) (hq : 2 ≤ q) (hql : q ≤ 37) :
    p % q ≠ 0 := by
  intro h0
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma fermatValid_of_prime {p : ℕ} (hp : p.Prime) (hge : 1899 ≤ p)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h31 : ¬ 31 ∣ p + 1) (h223 : ¬ 223 ∣ p + 1) :
    fermatValid p = true := by
  have hd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hd3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have h2 := prime_modPow_eq_one hp hd2
  have h3p := prime_modPow_eq_one hp hd3
  have hm := fun q (hq1 : 2 ≤ q) (hq2 : q ≤ 37) => prime_ge_1899_no_small_dvd hp hge hq1 hq2
  simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hge,
    hm 2 (by decide) (by decide)⟩, hm 3 (by decide) (by decide)⟩, hm 5 (by decide) (by decide)⟩,
    hm 7 (by decide) (by decide)⟩, hm 11 (by decide) (by decide)⟩, hm 13 (by decide) (by decide)⟩,
    hm 17 (by decide) (by decide)⟩, hm 19 (by decide) (by decide)⟩, hm 23 (by decide) (by decide)⟩,
    hm 29 (by decide) (by decide)⟩, hm 31 (by decide) (by decide)⟩, hm 37 (by decide) (by decide)⟩,
    fun h => h3 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h223 (Nat.dvd_of_mod_eq_zero h)⟩, h2⟩, h3p⟩

private lemma isCandZ_of_prime {z : ℕ} (hz : z.Prime) (hge : 5777 ≤ z) (hz3 : z % 3 = 1) :
    isCandZ z = true := by
  have hge1 : 1899 ≤ z := by omega
  have hd2 : ¬ z ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hd3 : ¬ z ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hm := fun q (hq1 : 2 ≤ q) (hq2 : q ≤ 37) => prime_ge_1899_no_small_dvd hz hge1 hq1 hq2
  have hz2 : z % 2 ≠ 0 := hm 2 (by decide) (by decide)
  have hz6 : z % 6 = 1 := by omega
  simp only [isCandZ, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz6,
    hm 5 (by decide) (by decide)⟩, hm 7 (by decide) (by decide)⟩, hm 11 (by decide) (by decide)⟩,
    hm 13 (by decide) (by decide)⟩, hm 17 (by decide) (by decide)⟩, hm 19 (by decide) (by decide)⟩,
    hm 23 (by decide) (by decide)⟩, hm 29 (by decide) (by decide)⟩, hm 31 (by decide) (by decide)⟩,
    hm 37 (by decide) (by decide)⟩, prime_modPow_eq_one hz hd2⟩, prime_modPow_eq_one hz hd3⟩

-- Exact rational potential Phi(d, p) and its fast Nat ceiling phiNat(d, p)
private def childExps : List ℕ := [1, 3, 5, 7, 9, 11, 13]
private def childExpsNo2 : List ℕ := [3, 5, 7, 9, 11, 13]
private def rootExps : List ℕ := [1, 3, 5, 7, 9, 11]

private def listMaxQ (init : ℚ) : List ℚ → ℚ
  | [] => init
  | x :: xs => listMaxQ (max init x) xs

private lemma le_listMaxQ_init (init : ℚ) (l : List ℚ) : init ≤ listMaxQ init l := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left init x).trans (ih (max init x))

private lemma mem_le_listMaxQ (init : ℚ) (l : List ℚ) {y : ℚ} (hy : y ∈ l) : y ≤ listMaxQ init l := by
  induction l generalizing init with
  | nil => cases hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact (le_max_right init y).trans (le_listMaxQ_init _ xs)
    · exact ih (max init x) hmem

private lemma listMaxQ_le {init B : ℚ} {l : List ℚ} (hi : init ≤ B) (hl : ∀ y ∈ l, y ≤ B) :
    listMaxQ init l ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max_le hi (hl x (List.mem_cons_self ..))) (fun y hy => hl y (List.mem_cons_of_mem _ hy))

private lemma listMaxQ_mono {i1 i2 : ℚ} {l1 l2 : List ℚ} (hi : i1 ≤ i2)
    (hl : ∀ y ∈ l1, ∃ z ∈ l2, y ≤ z) : listMaxQ i1 l1 ≤ listMaxQ i2 l2 := by
  apply listMaxQ_le (hi.trans (le_listMaxQ_init i2 l2))
  intro y hy
  obtain ⟨z, hz, hyz⟩ := hl y hy
  exact hyz.trans (mem_le_listMaxQ i2 l2 hz)

private def Phi : ℕ → ℕ → ℚ
  | 0, p => 2 / ((p : ℚ) - 1)
  | d + 1, p =>
    1 / ((p : ℚ) + 1) +
      listMaxQ (2 / (11554 * (p : ℚ) - 2))
        (childExps.map fun a =>
          let q := 2 ^ a * p - 1
          if fermatValid q then Phi d q else 0)

private def PhiNo2 (d p : ℕ) : ℚ :=
  1 / ((p : ℚ) + 1) +
    listMaxQ (2 / (11554 * (p : ℚ) - 2))
      (childExpsNo2.map fun a =>
        let q := 2 ^ a * p - 1
        if fermatValid q then Phi d q else 0)

private lemma Phi_nonneg (d p : ℕ) (hp : 2 ≤ p) : 0 ≤ Phi d p := by
  cases d with
  | zero =>
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by norm_num) (by linarith)
  | succ d =>
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have h1 : (0 : ℚ) ≤ 1 / ((p : ℚ) + 1) := div_nonneg (by norm_num) (by linarith)
    have h2 : (0 : ℚ) ≤ 2 / (11554 * (p : ℚ) - 2) := div_nonneg (by norm_num) (by linarith)
    exact add_nonneg h1 (h2.trans (le_listMaxQ_init _ _))

private lemma Phi_succ_le (d : ℕ) : ∀ p, 2 ≤ p → Phi (d + 1) p ≤ Phi d p := by
  induction d with
  | zero =>
    intro p hp
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp only [Phi]
    have hmax : listMaxQ (2 / (11554 * (p : ℚ) - 2))
        (childExps.map fun a => if fermatValid (2 ^ a * p - 1) then 2 / ((2 ^ a * p - 1 : ℕ) - 1 : ℚ) else 0) ≤
        1 / ((p : ℚ) - 1) := by
      apply listMaxQ_le
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        split_ifs
        · have ha1 : 1 ≤ a := by
            simp only [childExps, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h2a : 2 ≤ 2 ^ a := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
          have hqge : 2 * p - 1 ≤ 2 ^ a * p - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_right p h2a) 1
          have hq2 : 2 * p - 2 ≤ (2 ^ a * p - 1) - 1 := by omega
          have hq2q : 2 * ((p : ℚ) - 1) ≤ ((2 ^ a * p - 1 : ℕ) : ℚ) - 1 := by
            have hge2 : 1 ≤ 2 ^ a * p := by nlinarith
            have hcast : ((2 ^ a * p - 1 : ℕ) : ℚ) = (2 ^ a : ℚ) * (p : ℚ) - 1 := by
              rw [Nat.cast_sub hge2]; push_cast; rfl
            have h2aq : (2 : ℚ) ≤ (2 ^ a : ℚ) := by exact_mod_cast h2a
            rw [hcast]; nlinarith
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        · exact div_nonneg (by norm_num) (by linarith)
    have hsum : 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) - 1) ≤ 2 / ((p : ℚ) - 1) := by
      have h1 : 1 / ((p : ℚ) + 1) ≤ 1 / ((p : ℚ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : (2 : ℚ) / ((p : ℚ) - 1) = 1 / ((p : ℚ) - 1) + 1 / ((p : ℚ) - 1) := by ring
      linarith
    linarith
  | succ d ih =>
    intro p hp
    dsimp only [Phi]
    gcongr
    apply listMaxQ_mono le_rfl
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    refine ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    split_ifs
    · have ha1 : 1 ≤ a := (by decide : ∀ x ∈ childExps, 1 ≤ x) a ha
      have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have h4 : 4 ≤ 2 ^ a * p := by nlinarith
      exact ih _ (by omega)
    · exact le_rfl

private lemma Phi_le_zero (d p : ℕ) (hp : 2 ≤ p) : Phi d p ≤ 2 / ((p : ℚ) - 1) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (Phi_succ_le d p hp).trans ih

private lemma PhiNo2_le_Phi (d p : ℕ) : PhiNo2 d p ≤ Phi (d + 1) p := by
  dsimp only [PhiNo2, Phi]
  gcongr
  apply listMaxQ_mono le_rfl
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  refine ⟨_, List.mem_map.mpr ⟨a, ?_, rfl⟩, le_rfl⟩
  simp only [childExpsNo2, childExps, List.mem_cons] at ha ⊢
  exact Or.inr ha

-- Fast Nat ceiling of Phi(d, p) * SCALE
private def listMaxN (init : ℕ) : List ℕ → ℕ
  | [] => init
  | x :: xs => listMaxN (max init x) xs

private lemma listMaxQ_le_listMaxN {iq : ℚ} {in_ : ℕ} {lq : List ℚ} {ln : List ℕ}
    (hlen : lq.length = ln.length)
    (hi : iq ≤ (in_ : ℚ) / (SCALE : ℚ))
    (hl : ∀ i (h1 : i < lq.length) (h2 : i < ln.length), lq[i] ≤ (ln[i] : ℚ) / (SCALE : ℚ)) :
    listMaxQ iq lq ≤ (listMaxN in_ ln : ℚ) / (SCALE : ℚ) := by
  induction lq generalizing iq in_ ln with
  | nil =>
    cases ln with
    | nil => exact hi
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ln with
    | nil => simp at hlen
    | cons y ys =>
      simp only [listMaxQ, listMaxN]
      apply ih (by simpa using hlen)
      · have hxy := hl 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at hxy
        have hsc : (0 : ℚ) ≤ (SCALE : ℚ) := by positivity
        exact max_le
          (hi.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left in_ y) hsc))
          (hxy.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right in_ y) hsc))
      · intro i h1 h2
        exact hl (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

private def phiNat : ℕ → ℕ → ℕ
  | 0, p => cdiv (2 * SCALE) (p - 1)
  | d + 1, p =>
    cdiv SCALE (p + 1) +
      listMaxN (cdiv (2 * SCALE) (11554 * p - 2))
        (childExps.map fun a =>
          let q := 2 ^ a * p - 1
          if fermatValid q then phiNat d q else 0)

private def phiNo2Nat (d p : ℕ) : ℕ :=
  cdiv SCALE (p + 1) +
    listMaxN (cdiv (2 * SCALE) (11554 * p - 2))
      (childExpsNo2.map fun a =>
        let q := 2 ^ a * p - 1
        if fermatValid q then phiNat d q else 0)

private lemma div_le_cdiv_div_scale {k b : ℕ} (hb : 0 < b) :
    (k : ℚ) / (b : ℚ) ≤ (cdiv (k * SCALE) b : ℚ) / (SCALE : ℚ) := by
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  rw [le_div_iff₀ hsc]
  have h1 := le_cdiv_div (a := k * SCALE) hb
  have hrew : ((k * SCALE : ℕ) : ℚ) / (b : ℚ) = (k : ℚ) / (b : ℚ) * (SCALE : ℚ) := by
    push_cast; ring
  linarith

private lemma Phi_le_phiNat (d : ℕ) : ∀ p, 2 ≤ p → Phi d p ≤ (phiNat d p : ℚ) / (SCALE : ℚ) := by
  induction d with
  | zero =>
    intro p hp
    dsimp only [Phi, phiNat]
    have h1 : (p : ℚ) - 1 = ((p - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [h1]
    exact div_le_cdiv_div_scale (k := 2) (by omega)
  | succ d ih =>
    intro p hp
    dsimp only [Phi, phiNat]
    rw [Nat.cast_add, add_div]
    apply add_le_add
    · have h1 : (p : ℚ) + 1 = ((p + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [h1]
      simpa using div_le_cdiv_div_scale (k := 1) (b := p + 1) (by omega)
    · apply listMaxQ_le_listMaxN (by simp)
      · have h1 : 11554 * (p : ℚ) - 2 = ((11554 * p - 2 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [h1]
        exact div_le_cdiv_div_scale (k := 2) (by omega)
      · intro i h1 h2
        simp only [List.getElem_map]
        split_ifs with hv
        · have ha1 : 1 ≤ childExps[i]'(by simpa using h1) :=
            (by decide : ∀ x ∈ childExps, 1 ≤ x) _ (List.getElem_mem _)
          have h2a : 2 ≤ 2 ^ childExps[i]'(by simpa using h1) :=
            Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
          have h4 : 4 ≤ 2 ^ childExps[i]'(by simpa using h1) * p := by nlinarith
          exact ih _ (by omega)
        · simp

private lemma PhiNo2_le_phiNo2Nat (d p : ℕ) (hp : 2 ≤ p) :
    PhiNo2 d p ≤ (phiNo2Nat d p : ℚ) / (SCALE : ℚ) := by
  dsimp only [PhiNo2, phiNo2Nat]
  rw [Nat.cast_add, add_div]
  apply add_le_add
  · have h1 : (p : ℚ) + 1 = ((p + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [h1]
    simpa using div_le_cdiv_div_scale (k := 1) (b := p + 1) (by omega)
  · apply listMaxQ_le_listMaxN (by simp)
    · have h1 : 11554 * (p : ℚ) - 2 = ((11554 * p - 2 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h1]
      exact div_le_cdiv_div_scale (k := 2) (by omega)
    · intro i h1 h2
      simp only [List.getElem_map]
      split_ifs with hv
      · have ha1 : 1 ≤ childExpsNo2[i]'(by simpa using h1) :=
          (by decide : ∀ x ∈ childExpsNo2, 1 ≤ x) _ (List.getElem_mem _)
        have h2a : 2 ≤ 2 ^ childExpsNo2[i]'(by simpa using h1) :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        have h4 : 4 ≤ 2 ^ childExpsNo2[i]'(by simpa using h1) * p := by nlinarith
        exact Phi_le_phiNat d _ (by omega)
      · simp

-- Universal mod-105 upper bound on Phi(d, p) * (p - 2)
private def okMod (x : ℕ) : Bool :=
  (x % 3 != 0) && (x % 5 != 0) && (x % 7 != 0) &&
  ((x + 1) % 3 != 0) && ((x + 1) % 5 != 0) && ((x + 1) % 7 != 0)

private lemma okMod_of_fermatValid {p : ℕ} (h : fermatValid p = true) : okMod (p % 105) = true := by
  simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
  simp only [okMod, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

private def phiMod : ℕ → ℕ → ℚ
  | 0, _ => 2
  | d + 1, r =>
    1 + listMaxQ (2 / 11550)
      (childExps.map fun a =>
        let nr := (2 ^ a * r + 104) % 105
        if okMod nr then phiMod d nr / (2 : ℚ) ^ a else 0)

private lemma phiMod_nonneg (d r : ℕ) : 0 ≤ phiMod d r := by
  cases d with
  | zero => dsimp only [phiMod]; norm_num
  | succ d =>
    dsimp only [phiMod]
    exact add_nonneg (by norm_num) ((by norm_num : (0 : ℚ) ≤ 2 / 11550).trans (le_listMaxQ_init _ _))

private lemma Phi_le_phiMod (d : ℕ) : ∀ p, 5777 ≤ p → Phi d p ≤ phiMod d (p % 105) / ((p : ℚ) - 2) := by
  induction d with
  | zero =>
    intro p hp
    have hpq : (5777 : ℚ) ≤ p := by exact_mod_cast hp
    dsimp only [Phi, phiMod]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  | succ d ih =>
    intro p hp
    have hpq : (5777 : ℚ) ≤ p := by exact_mod_cast hp
    have hp2pos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
    dsimp only [Phi, phiMod]
    rw [add_div]
    apply add_le_add
    · rw [div_le_div_iff₀ (by linarith) hp2pos]; linarith
    · rw [le_div_iff₀ hp2pos]
      have hmul : listMaxQ (2 / (11554 * (p : ℚ) - 2))
          (childExps.map fun a => if fermatValid (2 ^ a * p - 1) then Phi d (2 ^ a * p - 1) else 0) * ((p : ℚ) - 2) ≤
          listMaxQ (2 / 11550)
            (childExps.map fun a => if okMod ((2 ^ a * (p % 105) + 104) % 105) then
              phiMod d ((2 ^ a * (p % 105) + 104) % 105) / (2 : ℚ) ^ a else 0) := by
        rw [← le_div_iff₀ hp2pos]
        apply listMaxQ_le
        · have h0 : 2 / (11554 * (p : ℚ) - 2) ≤ (2 / 11550 : ℚ) / ((p : ℚ) - 2) := by
            rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          exact h0.trans (div_le_div_of_nonneg_right (le_listMaxQ_init _ _) hp2pos.le)
        · intro y hy
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          split_ifs with hv
          · have ha1 : 1 ≤ a := by
              simp only [childExps, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
            have hqge : 5777 ≤ 2 ^ a * p - 1 := by have h11 : 11554 ≤ 2 ^ a * p := (by nlinarith); omega
            have hmod : (2 ^ a * p - 1) % 105 = (2 ^ a * (p % 105) + 104) % 105 := by
              have h1 : 1 ≤ 2 ^ a * p := by nlinarith
              have h2 : (2 ^ a * p - 1) + 1 = 2 ^ a * p := Nat.sub_add_cancel h1
              have h3 : 2 ^ a * p % 105 = 2 ^ a * (p % 105) % 105 := by
                rw [Nat.mul_mod, Nat.mul_mod (2 ^ a) (p % 105), Nat.mod_mod]
              omega
            have hok : okMod ((2 ^ a * (p % 105) + 104) % 105) = true := hmod ▸ okMod_of_fermatValid hv
            have hih := ih (2 ^ a * p - 1) hqge
            rw [hmod] at hih
            have hq2 : (2 : ℚ) ^ a * ((p : ℚ) - 2) ≤ ((2 ^ a * p - 1 : ℕ) : ℚ) - 2 := by
              have hge1 : 1 ≤ 2 ^ a * p := by nlinarith
              have hcast : ((2 ^ a * p - 1 : ℕ) : ℚ) = (2 : ℚ) ^ a * (p : ℚ) - 1 := by
                rw [Nat.cast_sub hge1]; push_cast; rfl
              have h2aq : (2 : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast h2a
              rw [hcast]; linarith
            have hstep : phiMod d ((2 ^ a * (p % 105) + 104) % 105) / (((2 ^ a * p - 1 : ℕ) : ℚ) - 2) ≤
                (phiMod d ((2 ^ a * (p % 105) + 104) % 105) / (2 : ℚ) ^ a) / ((p : ℚ) - 2) := by
              rw [div_div]
              exact div_le_div_of_nonneg_left (phiMod_nonneg d _) (by positivity) hq2
            have hmem : (if okMod ((2 ^ a * (p % 105) + 104) % 105) then
                phiMod d ((2 ^ a * (p % 105) + 104) % 105) / (2 : ℚ) ^ a else 0) ∈
                (childExps.map fun a => if okMod ((2 ^ a * (p % 105) + 104) % 105) then
                  phiMod d ((2 ^ a * (p % 105) + 104) % 105) / (2 : ℚ) ^ a else 0) :=
              List.mem_map.mpr ⟨a, ha, rfl⟩
            have hmem' := mem_le_listMaxQ (2 / 11550) _ hmem
            rw [if_pos hok] at hmem'
            exact (hih.trans hstep).trans (div_le_div_of_nonneg_right hmem' hp2pos.le)
          · exact div_nonneg ((by norm_num : (0 : ℚ) ≤ 2 / 11550).trans (le_listMaxQ_init _ _)) hp2pos.le
      exact hmul

private def uMod (r : ℕ) : ℚ :=
  (rootExps.map fun a =>
    let nr := (2 ^ a * r + 104) % 105
    if okMod nr then phiMod 3 nr / (2 : ℚ) ^ a else 0).sum + 3 / 8192

private theorem ok_uMod :
    ((List.range 105).all fun r =>
      if r % 3 == 1 && r % 5 != 0 && r % 7 != 0 then decide (uMod r ≤ 12525 / 10000) else true) = true := by
  decide +kernel

-- Fast Nat upper bound uNat(z) for z % 3 = 1, plus skip_triple variant for special7
private def uNat (z : ℕ) : ℕ :=
  cdiv SCALE (z * z + 1) +
    (rootExps.map fun a =>
      let p := 2 ^ a * z - 1
      if fermatValid p then phiNat 3 p else 0).sum +
    cdiv (3 * SCALE) (8192 * z)

private def uNatSkip (z : ℕ) : ℕ :=
  let v0 := cdiv SCALE (z * z + 1)
  let tail := cdiv (3 * SCALE) (8192 * z)
  let t1 := if fermatValid (2 * z - 1) then phiNat 3 (2 * z - 1) else 0
  let t1_no2 := if fermatValid (2 * z - 1) then phiNo2Nat 2 (2 * z - 1) else 0
  let t3 := if fermatValid (8 * z - 1) then phiNat 3 (8 * z - 1) else 0
  let rest := ([5, 7, 9, 11] : List ℕ).map (fun a =>
    let p := 2 ^ a * z - 1
    if fermatValid p then phiNat 3 p else 0) |>.sum
  max (v0 + t3 + rest + tail) (max (v0 + t1 + rest + tail) (v0 + t1_no2 + t3 + rest + tail))

private def isSpecial7 (z : ℕ) : Bool :=
  z == 6841 || z == 10321 || z == 15391 || z == 17839 || z == 22531 || z == 30781 || z == 35311

-- Check k = 8: u_z / SCALE <= 1 / z + 254 / 120000000
-- Multiply by 120000000 * SCALE * z:
--   120000000 * u_z * z <= (120000000 + 254 * z) * SCALE
-- Simplify / 2000000: 60 * u_z * z <= (60 + ...)? Keep clean: 60000000 * u_z * z <= (60000000 + 127 * z) * SCALE
private def checkZ8 (z : ℕ) : Bool :=
  if isCandZ z then
    let u := if isSpecial7 z then uNatSkip z else uNat z
    decide (60000000 * u * z ≤ (60000000 + 127 * z) * SCALE)
  else true

-- Check k = 9 (z >= 6302, z != 6841): u_z / SCALE <= 115 / (100 * z) + 104 / 120000000
-- Multiply by 15000000 * SCALE * z:
--   15000000 * u_z * z <= (17250000 + 13 * z) * SCALE
private def checkZ9 (z : ℕ) : Bool :=
  if decide (6302 ≤ z) && (z != 6841) && isCandZ z then
    decide (15000000 * uNat z * z ≤ (17250000 + 13 * z) * SCALE)
  else true

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let z := 6 * (lo + i) + 1
    checkZ8 z && checkZ9 z

-- Range k in [963, 20000) covers all z = 6*k + 1 in [5779, 120000)!
-- Split into 10 chunks of 2000 for fast kernel verification!
private theorem ok_c0 : checkRange 963 2000 = true := by decide +kernel
private theorem ok_c1 : checkRange 2963 2000 = true := by decide +kernel
private theorem ok_c2 : checkRange 4963 2000 = true := by decide +kernel
private theorem ok_c3 : checkRange 6963 2000 = true := by decide +kernel
private theorem ok_c4 : checkRange 8963 2000 = true := by decide +kernel
private theorem ok_c5 : checkRange 10963 2000 = true := by decide +kernel
private theorem ok_c6 : checkRange 12963 2000 = true := by decide +kernel
private theorem ok_c7 : checkRange 14963 2000 = true := by decide +kernel
private theorem ok_c8 : checkRange 16963 2000 = true := by decide +kernel
private theorem ok_c9 : checkRange 18963 1037 = true := by decide +kernel

private theorem checkRange_mem {lo len i : ℕ} (h : checkRange lo len = true) (hi : i < len) :
    checkZ8 (6 * (lo + i) + 1) = true ∧ checkZ9 (6 * (lo + i) + 1) = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact h i hi

private theorem check_all_lt_120000 {z : ℕ} (hz6 : z % 6 = 1) (hge : 5777 ≤ z) (hlt : z < 120000) :
    checkZ8 z = true ∧ checkZ9 z = true := by
  let k := z / 6
  have hzk : z = 6 * k + 1 := by omega
  have hklo : 963 ≤ k := by omega
  have hkhi : k < 20000 := by omega
  rw [hzk]
  by_cases h0 : k < 2963
  · simpa [show 963 + (k - 963) = k by omega] using checkRange_mem ok_c0 (i := k - 963) (by omega)
  by_cases h1 : k < 4963
  · simpa [show 2963 + (k - 2963) = k by omega] using checkRange_mem ok_c1 (i := k - 2963) (by omega)
  by_cases h2 : k < 6963
  · simpa [show 4963 + (k - 4963) = k by omega] using checkRange_mem ok_c2 (i := k - 4963) (by omega)
  by_cases h3 : k < 8963
  · simpa [show 6963 + (k - 6963) = k by omega] using checkRange_mem ok_c3 (i := k - 6963) (by omega)
  by_cases h4 : k < 10963
  · simpa [show 8963 + (k - 8963) = k by omega] using checkRange_mem ok_c4 (i := k - 8963) (by omega)
  by_cases h5 : k < 12963
  · simpa [show 10963 + (k - 10963) = k by omega] using checkRange_mem ok_c5 (i := k - 10963) (by omega)
  by_cases h6 : k < 14963
  · simpa [show 12963 + (k - 12963) = k by omega] using checkRange_mem ok_c6 (i := k - 12963) (by omega)
  by_cases h7 : k < 16963
  · simpa [show 14963 + (k - 14963) = k by omega] using checkRange_mem ok_c7 (i := k - 14963) (by omega)
  by_cases h8 : k < 18963
  · simpa [show 16963 + (k - 16963) = k by omega] using checkRange_mem ok_c8 (i := k - 16963) (by omega)
  · simpa [show 18963 + (k - 18963) = k by omega] using checkRange_mem ok_c9 (i := k - 18963) (by omega)

-- Explicit fixed-root values verified by decide +kernel
private theorem ok_fixed_vals :
    phiNat 3 8191 ≤ 183142735 ∧
    phiNat 3 131071 ≤ 7899482 ∧
    phiNat 3 524287 ≤ 2861493 ∧
    phiNat 3 7927 ≤ 126157054 ∧
    phiNat 3 228223 ≤ 4415899 ∧
    uNat 6841 ≤ 175971000 := by
  decide +kernel

-- Small composite/exclusion checks for fixed roots {1, 19, 991, 1783}
private theorem ok_small_fixed_roots :
    ((List.range 23).all fun a =>
      if a == 13 || a == 17 || a == 19 then true else !fermatValid (2 ^ a - 1)) = true ∧
    ((List.range 5).all fun a =>
      if a == 3 then true else !fermatValid (2 ^ a * 991 - 1)) = true ∧
    ((List.range 9).all fun a =>
      if a == 7 then true else !fermatValid (2 ^ a * 1783 - 1)) = true ∧
    ((List.range 9).all fun a => !fermatValid (2 ^ a * (19 * 1783) - 1)) = true ∧
    ((List.range 16).all fun a => !fermatValid (2 ^ a * 19 - 1)) = true := by
  decide +kernel

private theorem ok_no_small_7927 :
    (([1, 19, 991, 1783] : List ℕ).all fun m =>
      (List.range 13).all fun k =>
        if decide (2 ^ k * m - 1 < 7927) then !fermatValid (2 ^ k * m - 1) else true) = true := by
  decide +kernel

-- Helper 1: 1 + ∑ x_i ≤ ∏ (1 + x_i) for x_i ≥ 0
private lemma one_add_sum_le_prod_one_add {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    1 + ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 + f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hsum : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

-- Helper 2: loss_product_inv: ∏ (1 - u_i)⁻¹ ≤ (1 - ∑ u_i)⁻¹ when 0 ≤ u_i ≤ 1 and ∑ u_i < 1
private lemma one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α] (s : Finset α) (u : α → ℚ)
    (hu0 : ∀ x ∈ s, 0 ≤ u x) (hu1 : ∀ x ∈ s, u x ≤ 1) :
    1 - ∑ x ∈ s, u x ≤ ∏ x ∈ s, (1 - u x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 := hu0 a (Finset.mem_insert_self a s)
    have h1 := hu1 a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx => hu0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hu1 x (Finset.mem_insert_of_mem hx))
    have hs0 : 0 ≤ ∑ x ∈ s, u x := Finset.sum_nonneg fun x hx => hu0 x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma prod_one_sub_inv_le {α : Type*} [DecidableEq α] (s : Finset α) (u : α → ℚ)
    (hu0 : ∀ x ∈ s, 0 ≤ u x) (hu1 : ∀ x ∈ s, u x < 1) (hsum : ∑ x ∈ s, u x < 1) :
    ∏ x ∈ s, (1 - u x)⁻¹ ≤ (1 - ∑ x ∈ s, u x)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  have hle := one_sub_sum_le_prod_one_sub s u hu0 (fun x hx => (hu1 x hx).le)
  exact inv_anti₀ (by linarith) hle

-- Helper 3: geometric tail sum of 2 / (2^a * M - 2) for odd/all a >= a0
private lemma sum_two_div_pow_tail {M a0 : ℕ} (hM : 1 ≤ M) (ha0 : 2 ≤ a0)
    (I : Finset ℕ) (hI : ∀ a ∈ I, a0 ≤ a) :
    ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) ≤
      (4 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := by
  by_cases hne : I.Nonempty
  · let N := I.max' hne
    have hsub : I ⊆ Finset.Icc a0 N := fun a ha => Finset.mem_Icc.mpr ⟨hI a ha, Finset.le_max' I a ha⟩
    have hstep1 : ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) ≤
        ∑ a ∈ Finset.Icc a0 N, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => by
        have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
        have h2a : (4 : ℚ) ≤ (2 : ℚ) ^ a := by
          have : 4 ≤ 2 ^ a := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (ha0.trans (Finset.mem_Icc.mp ha).1))
          exact_mod_cast this
        exact div_nonneg (by norm_num) (by nlinarith)
    -- Bound each term by (2 / (2^a0 * M - 2)) * (1/2)^(a - a0)
    have hterm : ∀ a ∈ Finset.Icc a0 N,
        (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) ≤
          (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * ((1 / 2 : ℚ) ^ (a - a0)) := by
      intro a ha
      have hle := (Finset.mem_Icc.mp ha).1
      have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
      have h2a0 : (4 : ℚ) ≤ (2 : ℚ) ^ a0 := by
        have : 4 ≤ 2 ^ a0 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0)
        exact_mod_cast this
      have h2eq : (2 : ℚ) ^ a = (2 : ℚ) ^ a0 * (2 : ℚ) ^ (a - a0) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hpow1 : (1 : ℚ) ≤ (2 : ℚ) ^ (a - a0) := one_le_pow₀ (by norm_num)
      have h4a : (4 : ℚ) ≤ (2 : ℚ) ^ a0 * (2 : ℚ) ^ (a - a0) := by nlinarith
      have hden1 : (0 : ℚ) < (2 : ℚ) ^ a * (M : ℚ) - 2 := by rw [h2eq]; nlinarith
      have hden2 : (0 : ℚ) < ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (2 : ℚ) ^ (a - a0) :=
        mul_pos (by nlinarith) (by positivity)
      rw [one_div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ hden1 hden2]
      rw [h2eq]; nlinarith
    have ha0N : a0 ≤ N := hI _ (Finset.max'_mem I hne)
    have hgeom : ∑ a ∈ Finset.Icc a0 N, (1 / 2 : ℚ) ^ (a - a0) ≤ 2 := by
      have hbij : ∑ a ∈ Finset.Icc a0 N, (1 / 2 : ℚ) ^ (a - a0) =
          ∑ j ∈ Finset.range (N - a0 + 1), (1 / 2 : ℚ) ^ j := by
        apply Finset.sum_nbij (fun a => a - a0)
        · intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨a0 + j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℚ) ≠ 1)]
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (N - a0 + 1) := by positivity
      have hrew : ((1 / 2 : ℚ) ^ (N - a0 + 1) - 1) / ((1 / 2 : ℚ) - 1) = 2 * (1 - (1 / 2 : ℚ) ^ (N - a0 + 1)) := by ring
      rw [hrew]; linarith
    have hbase_nn : (0 : ℚ) ≤ 2 / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := by
      have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
      have h2a0 : (4 : ℚ) ≤ (2 : ℚ) ^ a0 := by
        have : 4 ≤ 2 ^ a0 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0)
        exact_mod_cast this
      exact div_nonneg (by norm_num) (by nlinarith)
    calc ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2)
        ≤ ∑ a ∈ Finset.Icc a0 N, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) := hstep1
      _ ≤ ∑ a ∈ Finset.Icc a0 N, (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (1 / 2 : ℚ) ^ (a - a0) := Finset.sum_le_sum hterm
      _ = (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * ∑ a ∈ Finset.Icc a0 N, (1 / 2 : ℚ) ^ (a - a0) := (Finset.mul_sum ..).symm
      _ ≤ (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * 2 := mul_le_mul_of_nonneg_left hgeom hbase_nn
      _ = (4 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
    have h2a0 : (4 : ℚ) ≤ (2 : ℚ) ^ a0 := by
      have : 4 ≤ 2 ^ a0 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0)
      exact_mod_cast this
    exact div_nonneg (by norm_num) (by nlinarith)

-- Helper 4: geometric tail sum for parity-restricted exponents (step 2 -> factor 4/3, i.e. 8/3 / (2^a0 * M - 2))
private lemma sum_two_div_pow_step2 {M a0 par : ℕ} (hM : 1 ≤ M) (ha0 : 2 ≤ a0) (hpar : a0 % 2 = par)
    (I : Finset ℕ) (hI : ∀ a ∈ I, a0 ≤ a ∧ a % 2 = par) :
    ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) ≤
      (8 / 3 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := by
  by_cases hne : I.Nonempty
  · let N := (I.max' hne - a0) / 2
    let J := I.image fun a => (a - a0) / 2
    have hrew : ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M : ℚ) - 2) =
        ∑ j ∈ J, (2 : ℚ) / ((2 : ℚ) ^ (a0 + 2 * j) * (M : ℚ) - 2) := by
      dsimp only [J]
      rw [Finset.sum_image (by
        intro a ha b hb heq
        dsimp only at heq
        have h1 := hI a ha; have h2 := hI b hb; omega)]
      apply Finset.sum_congr rfl
      intro a ha
      have h1 := hI a ha
      have : a0 + 2 * ((a - a0) / 2) = a := by omega
      rw [this]
    rw [hrew]
    have hsub : J ⊆ Finset.range (N + 1) := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      have hle := Finset.le_max' I a ha
      rw [Finset.mem_range]; dsimp only [N]; omega
    have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
    have h2a0 : (4 : ℚ) ≤ (2 : ℚ) ^ a0 := by
      have : 4 ≤ 2 ^ a0 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0)
      exact_mod_cast this
    have hstep1 : ∑ j ∈ J, (2 : ℚ) / ((2 : ℚ) ^ (a0 + 2 * j) * (M : ℚ) - 2) ≤
        ∑ j ∈ Finset.range (N + 1), (2 : ℚ) / ((2 : ℚ) ^ (a0 + 2 * j) * (M : ℚ) - 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
        have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (a0 + 2 * j) := by
          have : 4 ≤ 2 ^ (a0 + 2 * j) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
          exact_mod_cast this
        exact div_nonneg (by norm_num) (by nlinarith)
    have hterm : ∀ j ∈ Finset.range (N + 1),
        (2 : ℚ) / ((2 : ℚ) ^ (a0 + 2 * j) * (M : ℚ) - 2) ≤
          (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (1 / 4 : ℚ) ^ j := by
      intro j _
      have hpow : (2 : ℚ) ^ (a0 + 2 * j) = (2 : ℚ) ^ a0 * (4 : ℚ) ^ j := by
        rw [pow_add, pow_mul]; norm_num
      have h4j : (1 : ℚ) ≤ (4 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have h4a : (4 : ℚ) ≤ (2 : ℚ) ^ a0 * (4 : ℚ) ^ j := by nlinarith
      have hden1 : (0 : ℚ) < (2 : ℚ) ^ (a0 + 2 * j) * (M : ℚ) - 2 := by rw [hpow]; nlinarith
      have hden2 : (0 : ℚ) < ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (4 : ℚ) ^ j :=
        mul_pos (by nlinarith) (by positivity)
      rw [one_div_pow, div_mul_div_comm, mul_one, div_le_div_iff₀ hden1 hden2]
      rw [hpow]; nlinarith
    have hgeom : ∑ j ∈ Finset.range (N + 1), (1 / 4 : ℚ) ^ j ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℚ) ≠ 1)]
      have hpos : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ (N + 1) := by positivity
      have hrew : ((1 / 4 : ℚ) ^ (N + 1) - 1) / ((1 / 4 : ℚ) - 1) = (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ (N + 1)) := by ring
      rw [hrew]; linarith
    have hbase_nn : (0 : ℚ) ≤ 2 / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := div_nonneg (by norm_num) (by nlinarith)
    calc ∑ j ∈ J, _ ≤ ∑ j ∈ Finset.range (N + 1), _ := hstep1
      _ ≤ ∑ j ∈ Finset.range (N + 1), (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (1 / 4 : ℚ) ^ j :=
          Finset.sum_le_sum hterm
      _ = (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * ∑ j ∈ Finset.range (N + 1), (1 / 4 : ℚ) ^ j :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) * (4 / 3) := mul_le_mul_of_nonneg_left hgeom hbase_nn
      _ = (8 / 3 : ℚ) / ((2 : ℚ) ^ a0 * (M : ℚ) - 2) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hM1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
    have h2a0 : (4 : ℚ) ≤ (2 : ℚ) ^ a0 := by
      have : 4 ≤ 2 ^ a0 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha0)
      exact_mod_cast this
    exact div_nonneg (by norm_num) (by nlinarith)

-- Helper 5: Smooth reciprocal sum over S-smooth numbers of degree >= 2!
private lemma smooth_recip_deg_ge_two {S : Finset ℕ} (hS : ∀ z ∈ S, z.Prime ∧ 2 ≤ z)
    (Ms : Finset ℕ) (hMs : ∀ M ∈ Ms, 0 < M ∧ M.primeFactors ⊆ S ∧ M ≠ 1 ∧ M ∉ S) :
    ∑ M ∈ Ms, (1 : ℚ) / (M : ℚ) ≤ (∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹) - 1 - ∑ z ∈ S, (1 : ℚ) / (z : ℚ) := by
  classical
  have h1_not : (1 : ℕ) ∉ Ms := fun h => (hMs 1 h).2.2.1 rfl
  have hdisj_S : Disjoint Ms S := Finset.disjoint_left.mpr fun M hM hMS => (hMs M hM).2.2.2 hMS
  have h1_notS : (1 : ℕ) ∉ S := fun h => (hS 1 h).1.ne_one rfl
  let F := insert 1 (S ∪ Ms)
  have hsum_F : ∑ M ∈ F, (1 : ℚ) / (M : ℚ) = 1 + (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + ∑ M ∈ Ms, (1 : ℚ) / (M : ℚ) := by
    dsimp only [F]
    rw [Finset.sum_insert (by simp [h1_not, h1_notS]), Finset.sum_union hdisj_S.symm]
    norm_num; ring
  have hF_prop : ∀ M ∈ F, 0 < M ∧ M.primeFactors ⊆ S := by
    intro M hM
    rcases Finset.mem_insert.mp hM with rfl | hSM
    · exact ⟨by decide, by simp⟩
    · rcases Finset.mem_union.mp hSM with hMS | hMM
      · exact ⟨by have := (hS M hMS).2; omega, by
          rw [(hS M hMS).1.primeFactors]; exact Finset.singleton_subset_iff.mpr hMS⟩
      · exact ⟨(hMs M hMM).1, (hMs M hMM).2.1⟩
  have hrec : ∀ M ∈ F, ∏ z ∈ S, z ^ M.factorization z = M := by
    intro M hM
    obtain ⟨hpos, hsub⟩ := hF_prop M hM
    rw [← Finset.prod_subset hsub (fun z _ hzm => by
      have : M.factorization z = 0 := by
        by_contra hne
        exact hzm (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
      rw [this, pow_zero])]
    exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  let E := F.sup id + 1
  have hbox : ∑ M ∈ F, (1 : ℚ) / (M : ℚ) ≤ ∏ z ∈ S, (∑ e ∈ Finset.range (E + 1), (1 / (z : ℚ)) ^ e) := by
    rw [Finset.prod_sum]
    let g : ℕ → (∀ z ∈ S, ℕ) := fun M z _ => M.factorization z
    have hmaps : ∀ M ∈ F, g M ∈ S.pi (fun _ => Finset.range (E + 1)) := by
      intro M hM
      rw [Finset.mem_pi]
      intro z hz
      rw [Finset.mem_range]
      have hMle : M ≤ F.sup id := Finset.le_sup (f := id) hM
      have hMpos := (hF_prop M hM).1
      have hdv : z ^ M.factorization z ∣ M := Nat.ordProj_dvd M z
      have hleM : z ^ M.factorization z ≤ M := Nat.le_of_dvd hMpos hdv
      have hpow1 : M.factorization z < 2 ^ M.factorization z := Nat.lt_two_pow_self
      have hpow2 : 2 ^ M.factorization z ≤ z ^ M.factorization z := Nat.pow_le_pow_left (hS z hz).2 _
      have hltM : M.factorization z < M := by omega
      dsimp only [g, E]; omega
    have hinj : Set.InjOn g F := by
      intro M1 hM1 M2 hM2 heq
      rw [← hrec M1 hM1, ← hrec M2 hM2]
      apply Finset.prod_congr rfl
      intro z hz
      have h1 : g M1 z hz = g M2 z hz := congr_fun (congr_fun heq z) hz
      dsimp only [g] at h1; rw [h1]
    have hval : ∀ M ∈ F, (1 : ℚ) / (M : ℚ) = ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (g M z.1 z.2) := by
      intro M hM
      have hr : (M : ℚ) = ∏ z ∈ S, (z : ℚ) ^ M.factorization z := by
        calc (M : ℚ) = ((∏ z ∈ S, z ^ M.factorization z : ℕ) : ℚ) := congrArg Nat.cast (hrec M hM).symm
          _ = ∏ z ∈ S, (z : ℚ) ^ M.factorization z := by push_cast; rfl
      dsimp only [g]
      rw [hr, one_div, ← Finset.prod_inv_distrib, Finset.prod_attach S (fun z => (1 / (z : ℚ)) ^ M.factorization z)]
      apply Finset.prod_congr rfl; intro z _; rw [one_div, inv_pow]
    have himg_eq : ∑ f ∈ F.image g, ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (f z.1 z.2) =
        ∑ M ∈ F, ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (g M z.1 z.2) :=
      Finset.sum_image hinj
    calc ∑ M ∈ F, (1 : ℚ) / (M : ℚ)
        = ∑ M ∈ F, ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (g M z.1 z.2) := Finset.sum_congr rfl hval
      _ = ∑ f ∈ F.image g, ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (f z.1 z.2) := himg_eq.symm
      _ ≤ ∑ f ∈ S.pi (fun _ => Finset.range (E + 1)), ∏ z ∈ S.attach, (1 / (z.1 : ℚ)) ^ (f z.1 z.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => by obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hf; exact hmaps M hM)
            (fun f _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hgeom_prod : ∏ z ∈ S, (∑ e ∈ Finset.range (E + 1), (1 / (z : ℚ)) ^ e) ≤
      ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ := by
    apply Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    intro z hz
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast (hS z hz).2
    have hne1 : (1 / (z : ℚ)) ≠ 1 := by rw [one_div, ne_eq, inv_eq_one]; linarith
    rw [geom_sum_eq hne1]
    have h1 : 1 - (1 / (z : ℚ)) ^ (E + 1) ≤ 1 := by
      have : (0 : ℚ) ≤ (1 / (z : ℚ)) ^ (E + 1) := by positivity
      linarith
    have hden : (0 : ℚ) < 1 - 1 / (z : ℚ) := by
      have : 1 / (z : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hz2
      linarith
    have hrew : ((1 / (z : ℚ)) ^ (E + 1) - 1) / (1 / (z : ℚ) - 1) =
        (1 - (1 / (z : ℚ)) ^ (E + 1)) / (1 - 1 / (z : ℚ)) := by
      rw [← neg_div_neg_eq]; ring
    rw [hrew, div_eq_mul_inv]
    calc (1 - (1 / (z : ℚ)) ^ (E + 1)) * (1 - 1 / (z : ℚ))⁻¹
        ≤ 1 * (1 - 1 / (z : ℚ))⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hden.le)
      _ = (1 - 1 / (z : ℚ))⁻¹ := one_mul _
  linarith

-- Helper 6: 1 ≤ ∏ x ∈ s, f x when ∀ x ∈ s, 1 ≤ f x
private lemma one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, (1 : ℚ) ≤ f x) : (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

-- Helper 7: (2 * n).factorization q = 1 for odd prime q with n.factorization q = 1
private lemma fac_two_mul_eq_one {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (h1 : n.factorization q = 1) : (2 * n).factorization q = 1 := by
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply]
  have h20 : (2 : ℕ).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  omega

private lemma not_sq_dvd_of_fac_eq_one {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (h : m.factorization p = 1) : ¬ p ^ 2 ∣ m := fun hsq => by
  have := (hp.pow_dvd_iff_le_factorization hm).mp hsq; omega

-- Helper 8: At most one p ∈ P' can have q ∣ p + 1 when (2 * n).factorization q = 1
private lemma unique_dvd_succ {n q : ℕ} {P' : Finset ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (h2n : (2 * n).factorization q = 1) (hdvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    {p1 p2 : ℕ} (hp1 : p1 ∈ P') (hp2 : p2 ∈ P') (h1 : q ∣ p1 + 1) (h2 : q ∣ p2 + 1) : p1 = p2 := by
  by_contra hne
  have hsub : ({p1, p2} : Finset ℕ) ⊆ P' := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod : (p1 + 1) * (p2 + 1) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hsub
    rw [Finset.prod_pair hne] at h
    exact h.trans hdvd
  have hsq : q ^ 2 ∣ 2 * n := by
    rw [sq]; exact (mul_dvd_mul h1 h2).trans hprod
  have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hsq
  omega

-- Helper 9: Modified potential Phi' (uses PhiNo2 2 on 2*s - 1 when s ∈ special7 ∧ 4*s - 3 ∉ P')
private noncomputable def Phi' (P' : Finset ℕ) (p : ℕ) : ℚ :=
  by
    classical
    exact if (∃ s : ℕ, isSpecial7 s = true ∧ p = 2 * s - 1 ∧ 4 * s - 3 ∉ P') then PhiNo2 2 p else Phi 3 p

private lemma Phi'_le_Phi (P' : Finset ℕ) (p : ℕ) : Phi' P' p ≤ Phi 3 p := by
  classical
  dsimp only [Phi']
  split_ifs
  · exact PhiNo2_le_Phi 2 p
  · exact le_rfl

private lemma Phi'_nonneg (P' : Finset ℕ) (p : ℕ) (hp : 2 ≤ p) : 0 ≤ Phi' P' p := by
  classical
  dsimp only [Phi']
  split_ifs
  · dsimp only [PhiNo2]
    have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact add_nonneg (div_nonneg (by norm_num) (by linarith))
      ((div_nonneg (by norm_num) (by linarith) : (0 : ℚ) ≤ 2 / (11554 * (p : ℚ) - 2)).trans (le_listMaxQ_init _ _))
  · exact Phi_nonneg 3 p hp

-- Helper 10: Every prime in P' satisfies 7927 ≤ p (by strong induction on p!)
private lemma P'_ge_7927 {P' S : Finset ℕ}
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 1899 ≤ p ∧ fermatValid p = true)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hno19sq : ∀ p ∈ P', ¬ 19 ^ 2 ∣ p + 1)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S) :
    ∀ p ∈ P', 7927 ≤ p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    have hpp := hP'_props p hp
    -- Case 1: some q ∈ P' divides p + 1 => q < p (since 2*q ≤ p + 1), so q ≥ 7927 => p ≥ 2*7927 - 1 ≥ 7927!
    by_cases hqP' : ∃ q ∈ P', q ∣ p + 1
    · obtain ⟨q, hqmem, hqdvd⟩ := hqP'
      have hqodd : q % 2 = 1 := by
        have hqp := (hP'_props q hqmem).1; have hqg := (hP'_props q hqmem).2.1
        obtain ⟨k, hk⟩ := hqp.odd_of_ne_two (by omega); omega
      have hpeven : 2 ∣ p + 1 := by
        obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)
      have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd hpeven hqdvd
      have h2qle : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q
      have hqlt : q < p := by omega
      have hq7927 : 7927 ≤ q := ih q hqlt hqmem
      omega
    -- Case 2: some z ∈ S divides p + 1 => 2 * z ≤ p + 1 => p ≥ 2 * 5777 - 1 = 11553 ≥ 7927!
    by_cases hzS : ∃ z ∈ S, z ∣ p + 1
    · obtain ⟨z, hzmem, hzdvd⟩ := hzS
      have hzp := (hS5777 z hzmem).1
      have hzge := (hS5777 z hzmem).2
      have hzodd : z % 2 = 1 := by obtain ⟨k, hk⟩ := hzp.odd_of_ne_two (by omega); omega
      have hpeven : 2 ∣ p + 1 := by
        obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
      have h2z : 2 * z ≤ p + 1 :=
        Nat.le_of_dvd (by omega) ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hzodd)).mul_dvd_of_dvd_of_dvd hpeven hzdvd)
      omega
    -- Case 3: every odd prime factor of p + 1 is in {19, 991, 1783}!
    -- If p < 7927, then ordCompl[2](p+1) has prime factors in {19, 991, 1783}.
    -- Check that NO p < 7927 has fermatValid p = true and odd part in {1, 19, 991, 1783, ...}!
    -- Specifically: if 991 ∣ p+1, p+1 = 2^a*991*u => if u=1, a <= 2 => ok_small_fixed_roots; if u>=19 => p >= 2*19*991-1 > 7927!
    -- If 1783 ∣ p+1 => a <= 2 => ok_small_fixed_roots!
    -- If 19 ∣ p+1 => a <= 8 => ok_small_fixed_roots!
    -- If odd part = 1 => 2^a - 1 with a <= 12 => ok_small_fixed_roots!
    by_contra hlt
    have hp_lt : p < 7927 := by omega
    let M := ordCompl[2] (p + 1)
    let a := (p + 1).factorization 2
    have hfac : 2 ^ a * M = p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hfac; omega
    have hModd : ¬ 2 ∣ M := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hMpf : ∀ q ∈ M.primeFactors, q = 19 ∨ q = 991 ∨ q = 1783 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hq2 : q ≠ 2 := fun h => hModd (h ▸ hqd)
      rcases hfac_sub p hp q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2)) with
        rfl | rfl | rfl | hP | hSm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd ⟨q, hP, hqd.trans (Nat.ordCompl_dvd (p + 1) 2)⟩ hqP'
      · exact absurd ⟨q, hSm, hqd.trans (Nat.ordCompl_dvd (p + 1) 2)⟩ hzS
    -- Also M is squarefree because n.factorization 19 = 991 = 1783 = 1! Wait: we don't even need squarefree if we check M ≤ 3963!
    -- Since p < 7927 and 2 ∣ p + 1: 2 * M ≤ p + 1 ≤ 7926 => M ≤ 3963!
    have h2a : 2 ≤ 2 ^ a := by
      have heven : 2 ∣ p + 1 := by
        obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
      have ha1 : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd (by omega) heven
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
    have hMle : M ≤ 3963 := by nlinarith
    -- Check M ∈ {1, 19, 361, 991, 1783}! (Since 19^3 = 6859 > 3963, 19*991 > 3963!)
    have hMrec : M = ∏ q ∈ M.primeFactors, q ^ M.factorization q :=
      Nat.prod_primeFactors_pow_factorization hMpos.ne'
    have hMsub : M.primeFactors ⊆ ({19, 991, 1783} : Finset ℕ) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hMpf q hq
    have hMval : M = 1 ∨ M = 19 ∨ M = 991 ∨ M = 1783 := by
      have hmul_eq : M = 19 ^ M.factorization 19 * 991 ^ M.factorization 991 * 1783 ^ M.factorization 1783 := by
        have h := Finset.prod_subset hMsub (f := fun q => q ^ M.factorization q) (fun q _ hqm => by
          have : M.factorization q = 0 := by
            by_contra hne; exact hqm (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
          rw [this, pow_zero])
        have hd1 : (19 : ℕ) ∉ ({991, 1783} : Finset ℕ) := by decide
        have hd2 : (991 : ℕ) ∉ ({1783} : Finset ℕ) := by decide
        calc M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := hMrec
          _ = ∏ q ∈ ({19, 991, 1783} : Finset ℕ), q ^ M.factorization q := h
          _ = 19 ^ M.factorization 19 * 991 ^ M.factorization 991 * 1783 ^ M.factorization 1783 := by
              rw [Finset.prod_insert hd1, Finset.prod_insert hd2, Finset.prod_singleton, mul_assoc]
      set e1 := M.factorization 19
      set e2 := M.factorization 991
      set e3 := M.factorization 1783
      have he19 : e1 ≤ 1 := by
        by_contra h2
        have h1 : 19 ^ 2 ∣ 19 ^ e1 := Nat.pow_dvd_pow 19 (by omega)
        have h2' : 19 ^ e1 ∣ M := Nat.ordProj_dvd M 19
        exact hno19sq p hp ((h1.trans h2').trans (Nat.ordCompl_dvd (p + 1) 2))
      have he991 : e2 ≤ 1 := by
        by_contra h2
        have h1 : 991 ^ 2 ≤ 991 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2' : 991 ^ e2 ≤ M := by
          rw [hmul_eq]
          have ha : 991 ^ e2 ≤ 19 ^ e1 * 991 ^ e2 := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
          exact ha.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
        have : 982081 ≤ M := le_trans (by decide : 982081 ≤ 991 ^ 2) (h1.trans h2')
        omega
      have he1783 : e3 ≤ 1 := by
        by_contra h2
        have h1 : 1783 ^ 2 ≤ 1783 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2' : 1783 ^ e3 ≤ M := by
          rw [hmul_eq]
          exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        have : 3179089 ≤ M := le_trans (by decide : 3179089 ≤ 1783 ^ 2) (h1.trans h2')
        omega
      interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;> norm_num at hmul_eq <;> omega
    have ha_lt : a < 13 := by
      by_contra hge13
      have : 8192 ≤ 2 ^ a := le_trans (by decide : 8192 ≤ 2 ^ 13) (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
    have hpeq : p = 2 ^ a * M - 1 := by omega
    have hfv : fermatValid (2 ^ a * M - 1) = true := hpeq ▸ hpp.2.2
    have hno_sm := ok_no_small_7927
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hno_sm
    have hbad := hno_sm M hMval a ha_lt
    have hlt_b : decide (2 ^ a * M - 1 < 7927) = true := decide_eq_true (by omega)
    rw [if_pos hlt_b, hfv] at hbad; cases hbad

-- Helper 11: Telescoping sum lemma on P'!
private lemma telescope_P' {n : ℕ} {P' S : Finset ℕ} (hn : n ≠ 0)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true ∧ (2 * n).factorization p = 1)
    (hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S) :
    let R_P := P'.filter fun p => 19 ∣ p + 1 ∨ 991 ∣ p + 1 ∨ 1783 ∣ p + 1 ∨ ∀ q ∈ P', ¬ q ∣ p + 1
    ∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1) ≤ ∑ r ∈ R_P, Phi' P' r := by
  classical
  intro R_P
  let C_P := P' \ R_P
  -- Every c ∈ C_P has NO factor 19, 991, 1783 in c + 1, and HAS a parent par(c) ∈ P' with par(c) ∣ c + 1!
  have hC_prop : ∀ c ∈ C_P, ¬ 19 ∣ c + 1 ∧ ¬ 991 ∣ c + 1 ∧ ¬ 1783 ∣ c + 1 ∧ ∃ q ∈ P', q ∣ c + 1 := by
    intro c hc
    obtain ⟨hcP', hcR⟩ := Finset.mem_sdiff.mp hc
    simp only [R_P, Finset.mem_filter, not_and, not_or, not_forall, not_not] at hcR
    obtain ⟨h19, h991, h1783, q, hq, hd⟩ := hcR hcP'
    exact ⟨h19, h991, h1783, q, hq, hd⟩
  -- Define par : ℕ → ℕ choosing a parent in P' for c ∈ C_P
  let par : ℕ → ℕ := fun c => if h : c ∈ C_P then (hC_prop c h).2.2.2.choose else 0
  have hpar_spec : ∀ c ∈ C_P, par c ∈ P' ∧ par c ∣ c + 1 := by
    intro c hc
    dsimp only [par]; rw [dif_pos hc]
    exact (hC_prop c hc).2.2.2.choose_spec
  -- par is INJECTIVE on C_P because every q ∈ P' has (2 * n).factorization q = 1!
  have hpar_inj : Set.InjOn par C_P := by
    intro c1 hc1 c2 hc2 heq
    have hs1 := hpar_spec c1 hc1
    have hs2 := hpar_spec c2 hc2
    rw [heq] at hs1
    have hq := hP'_props (par c2) hs2.1
    exact unique_dvd_succ hn hq.1 hq.2.2.2 hP'_dvd
      (Finset.mem_sdiff.mp hc1).1 (Finset.mem_sdiff.mp hc2).1 hs1.2 hs2.2
  -- Key potential step: for c ∈ C_P with q = par c, 1 / (q + 1) + Phi' P' c ≤ Phi' P' q!
  have hstep : ∀ c ∈ C_P, (1 : ℚ) / ((par c : ℚ) + 1) + Phi' P' c ≤ Phi' P' (par c) := by
    intro c hc
    obtain ⟨hqP', hqdvd⟩ := hpar_spec c hc
    obtain ⟨hc19, hc991, hc1783, _⟩ := hC_prop c hc
    set q := par c
    have hqp := hP'_props q hqP'
    have hcp := hP'_props c (Finset.mem_sdiff.mp hc).1
    have hPhi_c_le2 : Phi' P' c ≤ Phi 2 c :=
      (Phi'_le_Phi P' c).trans (Phi_succ_le 2 c (by omega))
    have hPhi_c_le0 : Phi' P' c ≤ 2 / ((c : ℚ) - 1) :=
      (Phi'_le_Phi P' c).trans (Phi_le_zero 3 c (by omega))
    -- Write c + 1 = 2^a * q * u where u is odd
    have hqodd : q % 2 = 1 := by
      obtain ⟨k, hk⟩ := hqp.1.odd_of_ne_two (by omega); omega
    have hceven : 2 ∣ c + 1 := by
      obtain ⟨k, hk⟩ := hcp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
    let a := (c + 1).factorization 2
    let M := ordCompl[2] (c + 1)
    have hfac : 2 ^ a * M = c + 1 := Nat.ordProj_mul_ordCompl_eq_self (c + 1) 2
    have ha1 : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd (by omega) hceven
    have hqM : q ∣ M := by
      have hcop : Nat.Coprime q (2 ^ a) := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)).pow_left a |>.symm
      exact hcop.dvd_of_dvd_mul_left (hfac.symm ▸ hqdvd)
    obtain ⟨u, hMu⟩ := hqM
    have hupos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hMu; rw [hMu, mul_zero] at hfac; omega
    have huodd : ¬ 2 ∣ u := fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (hMu ▸ dvd_mul_of_dvd_right h q)
    -- Case A: u > 1 => u has an odd prime factor r ∈ P' ∪ S => r ≥ 5777 => c + 1 ≥ 2 * 5777 * q = 11554 * q!
    -- Case B: u = 1 => c = 2^a * q - 1!
    --   Since fermatValid c = true and fermatValid q = true: c % 3 = 1 and q % 3 = 1, so a MUST be odd!
    --   If a ≥ 15: 2^a ≥ 32768 ≥ 11554, so c ≥ 11554 * q - 1!
    --   If a < 15: a ∈ [1, 3, 5, 7, 9, 11, 13]!
    have hcase : (11554 * q - 1 ≤ c) ∨ (a ∈ childExps ∧ c = 2 ^ a * q - 1) := by
      by_cases hu1 : u = 1
      · rw [hu1, mul_one] at hMu
        have hfac' : 2 ^ a * q = c + 1 := hMu ▸ hfac
        have hceq : c = 2 ^ a * q - 1 := by omega
        -- Prove a is odd from q % 3 = 1 and (c + 1) % 3 ≠ 0, c % 3 ≠ 0
        have ha_odd : a % 2 = 1 := by
          have hq3 : q % 3 = 1 := by
            have hv := hqp.2.2.1
            simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
            have h1 := hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
            have h2 := hv.1.1.1.1.1.1.2
            omega
          have hc3 : c % 3 = 1 := by
            have hv := hcp.2.2.1
            simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
            have h1 := hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
            have h2 := hv.1.1.1.1.1.1.2
            omega
          by_contra hev
          have h2mod : 2 ^ a % 3 = 1 := by
            obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
            rw [hk, pow_mul, Nat.pow_mod]; norm_num
          have hmul3 : (2 ^ a * q) % 3 = 1 := by rw [Nat.mul_mod, h2mod, hq3]
          omega
        by_cases ha15 : 15 ≤ a
        · left
          have h2a15 : 11554 ≤ 2 ^ a := Nat.le_trans (by decide : 11554 ≤ 2 ^ 15) (Nat.pow_le_pow_right (by decide) ha15)
          have : 11554 * q ≤ 2 ^ a * q := Nat.mul_le_mul_right q h2a15
          omega
        · right
          refine ⟨?_, hceq⟩
          simp only [childExps, List.mem_cons, List.not_mem_nil, or_false]
          omega
      · left
        obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hu1
        have hr2 : r ≠ 2 := fun h => huodd (h ▸ hrd)
        have hrc : r ∣ c + 1 := (hrd.trans (dvd_mul_left u q)).trans (hMu ▸ Nat.ordCompl_dvd (c + 1) 2)
        have hr5777 : 5777 ≤ r := by
          rcases hfac_sub c (Finset.mem_sdiff.mp hc).1 r hrp hr2 hrc with rfl | rfl | rfl | hP | hSm
          · exact absurd hrc hc19
          · exact absurd hrc hc991
          · exact absurd hrc hc1783
          · have := (hP'_props r hP).2.1; omega
          · exact (hS5777 r hSm).2
        have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        have hru : 5777 ≤ u := hr5777.trans (Nat.le_of_dvd hupos hrd)
        have hprod : 11554 * q ≤ 2 ^ a * (q * u) := by nlinarith
        have hfac' : 2 ^ a * (q * u) = c + 1 := hMu ▸ hfac
        omega
    -- Now conclude 1/(q+1) + Phi' P' c ≤ Phi' P' q in both cases of Phi' P' q!
    change (1 : ℚ) / ((q : ℚ) + 1) + Phi' P' c ≤ Phi' P' q
    conv_rhs => dsimp only [Phi']
    split_ifs with hspec
    · obtain ⟨s, hs7, hqs, hno43⟩ := hspec
      dsimp only [PhiNo2]
      apply add_le_add le_rfl
      rcases hcase with hbig | ⟨ha_mem, hceq⟩
      · have hle : 2 / ((c : ℚ) - 1) ≤ 2 / (11554 * (q : ℚ) - 2) := by
          have hc_q : 11554 * (q : ℚ) - 1 ≤ c := by
            have : 11554 * q ≤ c + 1 := by omega
            have hq_nat : (11554 * q : ℚ) ≤ (c : ℚ) + 1 := by exact_mod_cast this
            linarith
          have hqpos : (7927 : ℚ) ≤ q := by exact_mod_cast hqp.2.1
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        exact (hPhi_c_le0.trans hle).trans (le_listMaxQ_init _ _)
      · have ha_ne1 : a ≠ 1 := by
          intro h1
          rw [h1, pow_one, hqs] at hceq
          have hsge : 6841 ≤ s := by
            simp only [isSpecial7, Bool.or_eq_true, beq_iff_eq] at hs7
            rcases hs7 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
          have h2s : 2 * (2 * s - 1) = 4 * s - 2 := by omega
          have hc43 : c = 4 * s - 3 := by omega
          exact hno43 (hc43 ▸ (Finset.mem_sdiff.mp hc).1)
        have ha_no2 : a ∈ childExpsNo2 := by
          simp only [childExps, childExpsNo2, List.mem_cons] at ha_mem ⊢
          exact ha_mem.resolve_left ha_ne1
        have hmem : (if fermatValid (2 ^ a * q - 1) then Phi 2 (2 ^ a * q - 1) else 0) ∈
            (childExpsNo2.map fun a => if fermatValid (2 ^ a * q - 1) then Phi 2 (2 ^ a * q - 1) else 0) :=
          List.mem_map.mpr ⟨a, ha_no2, rfl⟩
        have hm := mem_le_listMaxQ (2 / (11554 * (q : ℚ) - 2)) _ hmem
        rw [← hceq, if_pos hcp.2.2.1] at hm
        exact hPhi_c_le2.trans hm
    · dsimp only [Phi]
      apply add_le_add le_rfl
      rcases hcase with hbig | ⟨ha_mem, hceq⟩
      · have hle : 2 / ((c : ℚ) - 1) ≤ 2 / (11554 * (q : ℚ) - 2) := by
          have : 11554 * q ≤ c + 1 := by omega
          have hq_nat : (11554 * q : ℚ) ≤ (c : ℚ) + 1 := by exact_mod_cast this
          have hqpos : (7927 : ℚ) ≤ q := by exact_mod_cast hqp.2.1
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        exact (hPhi_c_le0.trans hle).trans (le_listMaxQ_init _ _)
      · have hmem : (if fermatValid (2 ^ a * q - 1) then Phi 2 (2 ^ a * q - 1) else 0) ∈
            (childExps.map fun a => if fermatValid (2 ^ a * q - 1) then Phi 2 (2 ^ a * q - 1) else 0) :=
          List.mem_map.mpr ⟨a, ha_mem, rfl⟩
        have hm := mem_le_listMaxQ (2 / (11554 * (q : ℚ) - 2)) _ hmem
        rw [← hceq, if_pos hcp.2.2.1] at hm
        exact hPhi_c_le2.trans hm
  -- Now sum over P' = R_P ∪ C_P!
  let Img := C_P.image par
  have hImg_sub : Img ⊆ P' := by
    intro q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    exact (hpar_spec c hc).1
  have hsum_step : ∑ q ∈ Img, (1 : ℚ) / ((q : ℚ) + 1) + ∑ c ∈ C_P, Phi' P' c ≤ ∑ q ∈ Img, Phi' P' q := by
    dsimp only [Img]
    rw [Finset.sum_image hpar_inj, Finset.sum_image hpar_inj, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep
  have hsum_rest : ∑ q ∈ P' \ Img, (1 : ℚ) / ((q : ℚ) + 1) ≤ ∑ q ∈ P' \ Img, Phi' P' q := by
    apply Finset.sum_le_sum
    intro q hq
    have hqP' := (Finset.mem_sdiff.mp hq).1
    have hq7 := (hP'_props q hqP').2.1
    have hqq : (7927 : ℚ) ≤ q := by exact_mod_cast hq7
    dsimp only [Phi']
    split_ifs
    · dsimp only [PhiNo2]
      exact le_add_of_nonneg_right ((div_nonneg (by norm_num) (by linarith) : (0 : ℚ) ≤ 2 / (11554 * (q : ℚ) - 2)).trans (le_listMaxQ_init _ _))
    · dsimp only [Phi]
      exact le_add_of_nonneg_right ((div_nonneg (by norm_num) (by linarith) : (0 : ℚ) ≤ 2 / (11554 * (q : ℚ) - 2)).trans (le_listMaxQ_init _ _))
  have hP'_split1 : ∑ q ∈ P', (1 : ℚ) / ((q : ℚ) + 1) =
      ∑ q ∈ P' \ Img, (1 : ℚ) / ((q : ℚ) + 1) + ∑ q ∈ Img, (1 : ℚ) / ((q : ℚ) + 1) :=
    (Finset.sum_sdiff hImg_sub).symm
  have hP'_split2 : ∑ q ∈ P', Phi' P' q = ∑ q ∈ P' \ Img, Phi' P' q + ∑ q ∈ Img, Phi' P' q :=
    (Finset.sum_sdiff hImg_sub).symm
  have hR_sub : R_P ⊆ P' := Finset.filter_subset _ _
  have hP'_split3 : ∑ q ∈ P', Phi' P' q = ∑ c ∈ C_P, Phi' P' c + ∑ r ∈ R_P, Phi' P' r :=
    (Finset.sum_sdiff hR_sub).symm
  linarith

-- Helper 12a: Bound on B991 (at most 1 prime, Phi' ≤ 126157054 / SCALE)
private lemma bound_B991 {n : ℕ} {P' S : Finset ℕ} (hn : n ≠ 0)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    (h991_1 : (2 * n).factorization 991 = 1)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S)
    (B991 : Finset ℕ) (hB : ∀ r ∈ B991, r ∈ P' ∧ 991 ∣ r + 1) :
    ∑ r ∈ B991, Phi' P' r ≤ (126157054 : ℚ) / (SCALE : ℚ) := by
  classical
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  by_cases hne : B991.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have heq : B991 = {r0} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr => unique_dvd_succ hn prime_991 h991_1 hP'_dvd (hB r hr).1 (hB r0 hr0).1 (hB r hr).2 (hB r0 hr0).2,
        fun h => h ▸ hr0⟩
    rw [heq, Finset.sum_singleton]
    have hrP' := (hB r0 hr0).1
    have h991d := (hB r0 hr0).2
    have hpp := hP'_props r0 hrP'
    clear h991_1 hP'_dvd
    by_cases h7927 : r0 = 7927
    · rw [h7927]
      have h1 := (Phi'_le_Phi P' 7927).trans (Phi_le_phiNat 3 7927 (by decide))
      have h2 : (phiNat 3 7927 : ℚ) ≤ 126157054 := nat_cast_le_ofNat ok_fixed_vals.2.2.2.1
      exact h1.trans (div_le_div_of_nonneg_right h2 hsc.le)
    · have hrge : 31711 ≤ r0 := by
        by_contra hlt
        obtain ⟨a, ha_eq⟩ : ∃ x, x = (r0 + 1).factorization 2 := ⟨_, rfl⟩
        obtain ⟨M, hM_eq⟩ : ∃ x, x = ordCompl[2] (r0 + 1) := ⟨_, rfl⟩
        have hfac : 2 ^ a * M = r0 + 1 := ha_eq ▸ hM_eq ▸ Nat.ordProj_mul_ordCompl_eq_self (r0 + 1) 2
        have hModd : ¬ 2 ∣ M := hM_eq ▸ Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r0)
        have hMdvd : M ∣ r0 + 1 := hM_eq ▸ Nat.ordCompl_dvd (r0 + 1) 2
        have heven : 2 ∣ r0 + 1 := by
          clear h991d; obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by have := hpp.2.1; omega); exact ⟨k + 1, by omega⟩
        have ha1 : 1 ≤ a := ha_eq ▸ Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r0) heven
        clear ha_eq hM_eq
        have hcop : Nat.Coprime 991 (2 ^ a) := ((Nat.coprime_two_left.mpr ⟨495, rfl⟩).pow_left a).symm
        obtain ⟨u, hMu⟩ := hcop.dvd_of_dvd_mul_left (hfac.symm ▸ h991d)
        clear h991d hcop heven
        have hupos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hMu; rw [hMu, mul_zero] at hfac; omega
        have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        have hu1 : u = 1 := by
          by_contra hne1
          obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne1
          have hq2 : q ≠ 2 := fun h => hModd (hMu ▸ dvd_mul_of_dvd_right (h ▸ hqd) 991)
          have hqd' : q ∣ r0 + 1 := (hqd.trans (dvd_mul_left u 991)).trans (hMu ▸ hMdvd)
          have hq19 : 19 ≤ q := by
            rcases hfac_sub r0 hrP' q hqp hq2 hqd' with rfl | rfl | rfl | hP | hSm
            · decide
            · decide
            · decide
            · have := (hP'_props q hP).2.1; omega
            · have := (hS5777 q hSm).2; omega
          have hu19 : 19 ≤ u := hq19.trans (Nat.le_of_dvd hupos hqd)
          have hbig : 37658 ≤ 2 ^ a * (991 * u) :=
            le_trans (by decide : 37658 ≤ 2 * (991 * 19)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 991 hu19))
          rw [hMu] at hfac; omega
        rw [hu1, mul_one] at hMu
        have hfac' : 2 ^ a * 991 = r0 + 1 := hMu ▸ hfac
        have ha_lt5 : a < 5 := by
          by_contra hge5
          have h32 : 32 ≤ 2 ^ a := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
          have hbig : 31712 ≤ 2 ^ a * 991 := Nat.mul_le_mul_right 991 h32
          exact hlt (by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig)
        have ha_ne3 : a ≠ 3 := fun h3 => h7927 (by rw [h3] at hfac'; norm_num at hfac'; omega)
        have hok := ok_small_fixed_roots.2.1
        simp only [List.all_eq_true, List.mem_range] at hok
        have hbad := hok a ha_lt5
        simp only [beq_iff_eq, ha_ne3, ↓reduceIte, Bool.not_eq_true'] at hbad
        have hreq : 2 ^ a * 991 - 1 = r0 := by omega
        rw [hreq, hpp.2.2] at hbad; cases hbad
      have h1 := (Phi'_le_Phi P' r0).trans (Phi_le_zero 3 r0 (le_trans (by decide : 2 ≤ 7927) hpp.2.1))
      have h2 : (2 : ℚ) / ((r0 : ℚ) - 1) ≤ (126157054 : ℚ) / (SCALE : ℚ) := by
        have hrq : (31711 : ℚ) ≤ r0 := by exact_mod_cast hrge
        rw [div_le_div_iff₀ (by linarith) hsc]; dsimp only [SCALE]; push_cast; linarith
      exact h1.trans h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact div_nonneg (by norm_num) hsc.le

-- Helper 12b: Bound on B1783 (no 991, at most 1 prime, Phi' ≤ 4415899 / SCALE)
private lemma bound_B1783 {n : ℕ} {P' S : Finset ℕ} (hn : n ≠ 0)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    (h19_1 : (2 * n).factorization 19 = 1)
    (h1783_1 : (2 * n).factorization 1783 = 1)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S)
    (B1783 : Finset ℕ) (hB : ∀ r ∈ B1783, r ∈ P' ∧ 1783 ∣ r + 1 ∧ ¬ 991 ∣ r + 1) :
    ∑ r ∈ B1783, Phi' P' r ≤ (4415899 : ℚ) / (SCALE : ℚ) := by
  classical
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  by_cases hne : B1783.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have heq : B1783 = {r0} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr => unique_dvd_succ hn prime_1783 h1783_1 hP'_dvd (hB r hr).1 (hB r0 hr0).1 (hB r hr).2.1 (hB r0 hr0).2.1,
        fun h => h ▸ hr0⟩
    rw [heq, Finset.sum_singleton]
    obtain ⟨hrP', h1783d, hr_no991_raw⟩ := hB r0 hr0
    have hr_no991 : ∀ _ : Unit, ¬ 991 ∣ r0 + 1 := fun _ => hr_no991_raw
    clear hr_no991_raw
    have hpp := hP'_props r0 hrP'
    have hno19sq : ¬ 19 ^ 2 ∣ 2 * n := not_sq_dvd_of_fac_eq_one (mul_ne_zero (by decide) hn) prime_19 h19_1
    have hno1783sq : ¬ 1783 ^ 2 ∣ 2 * n := not_sq_dvd_of_fac_eq_one (mul_ne_zero (by decide) hn) prime_1783 h1783_1
    clear h19_1 h1783_1
    by_cases h228 : r0 = 228223
    · rw [h228]
      have h1 := (Phi'_le_Phi P' 228223).trans (Phi_le_phiNat 3 228223 (by decide))
      have h2 : (phiNat 3 228223 : ℚ) ≤ 4415899 := nat_cast_le_ofNat ok_fixed_vals.2.2.2.2.1
      exact h1.trans (div_le_div_of_nonneg_right h2 hsc.le)
    · have hrge : 912895 ≤ r0 := by
        by_contra hlt
        obtain ⟨a, ha_eq⟩ : ∃ x, x = (r0 + 1).factorization 2 := ⟨_, rfl⟩
        obtain ⟨M, hM_eq⟩ : ∃ x, x = ordCompl[2] (r0 + 1) := ⟨_, rfl⟩
        have hfac : 2 ^ a * M = r0 + 1 := ha_eq ▸ hM_eq ▸ Nat.ordProj_mul_ordCompl_eq_self (r0 + 1) 2
        have hModd : ¬ 2 ∣ M := hM_eq ▸ Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r0)
        have hMdvd : M ∣ r0 + 1 := hM_eq ▸ Nat.ordCompl_dvd (r0 + 1) 2
        have heven : 2 ∣ r0 + 1 := by
          clear h1783d; obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by have := hpp.2.1; omega); exact ⟨k + 1, by omega⟩
        have ha1 : 1 ≤ a := ha_eq ▸ Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r0) heven
        clear ha_eq hM_eq
        have hcop : Nat.Coprime 1783 (2 ^ a) := ((Nat.coprime_two_left.mpr ⟨891, rfl⟩).pow_left a).symm
        obtain ⟨u, hMu⟩ := hcop.dvd_of_dvd_mul_left (hfac.symm ▸ h1783d)
        clear h1783d hcop heven
        have hupos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hMu; rw [hMu, mul_zero] at hfac; omega
        have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
        have hfac' : 2 ^ a * (1783 * u) = r0 + 1 := hMu ▸ hfac
        have hu_case : u = 1 ∨ u = 19 := by
          by_cases hu1 : u = 1
          · exact Or.inl hu1
          obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hu1
          have hq2 : q ≠ 2 := fun h => hModd (hMu ▸ dvd_mul_of_dvd_right (h ▸ hqd) 1783)
          have hqd' : q ∣ r0 + 1 := (hqd.trans (dvd_mul_left u 1783)).trans (hMu ▸ hMdvd)
          have hq_eq19 : q = 19 := by
            rcases hfac_sub r0 hrP' q hqp hq2 hqd' with rfl | rfl | rfl | hP | hSm
            · rfl
            · exact absurd hqd' (hr_no991 ())
            · exact absurd (by
                have hd1 : 1783 * 1783 ∣ M := hMu ▸ mul_dvd_mul_left 1783 hqd
                rw [sq]; exact (hd1.trans hMdvd).trans ((Finset.dvd_prod_of_mem _ hrP').trans hP'_dvd)) hno1783sq
            · have hu5 : 5777 ≤ u := le_trans (le_trans (by decide : 5777 ≤ 7927) (hP'_props q hP).2.1) (Nat.le_of_dvd hupos hqd)
              have hbig : 912896 ≤ 2 ^ a * (1783 * u) :=
                le_trans (by decide : 912896 ≤ 2 * (1783 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 1783 hu5))
              exact absurd ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig)) hlt
            · have hu5 : 5777 ≤ u := le_trans (hS5777 q hSm).2 (Nat.le_of_dvd hupos hqd)
              have hbig : 912896 ≤ 2 ^ a * (1783 * u) :=
                le_trans (by decide : 912896 ≤ 2 * (1783 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 1783 hu5))
              exact absurd ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig)) hlt
          subst hq_eq19
          obtain ⟨v, huv⟩ := hqd
          have hv1 : v = 1 := by
            by_contra hvne1
            have hvpos : 0 < v := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at huv; omega
            obtain ⟨q2, hq2p, hq2d⟩ := Nat.exists_prime_and_dvd hvne1
            have hq2_2 : q2 ≠ 2 := fun h => hModd (hMu ▸ dvd_mul_of_dvd_right (huv ▸ dvd_mul_of_dvd_right (h ▸ hq2d) 19) 1783)
            have hq2_u : q2 ∣ u := huv ▸ hq2d.trans (dvd_mul_left v 19)
            have hq2' : q2 ∣ r0 + 1 := (hq2_u.trans (dvd_mul_left u 1783)).trans (hMu ▸ hMdvd)
            rcases hfac_sub r0 hrP' q2 hq2p hq2_2 hq2' with rfl | rfl | rfl | hP | hSm
            · exact absurd (by
                have hd1 : 19 * 19 ∣ M := hMu ▸ dvd_mul_of_dvd_right (huv ▸ mul_dvd_mul_left 19 hq2d) 1783
                rw [sq]; exact (hd1.trans hMdvd).trans ((Finset.dvd_prod_of_mem _ hrP').trans hP'_dvd)) hno19sq
            · exact absurd hq2' (hr_no991 ())
            · exact absurd (by
                have hd1 : 1783 * 1783 ∣ M := hMu ▸ mul_dvd_mul_left 1783 (huv ▸ dvd_mul_of_dvd_right hq2d 19)
                rw [sq]; exact (hd1.trans hMdvd).trans ((Finset.dvd_prod_of_mem _ hrP').trans hP'_dvd)) hno1783sq
            · have hv5 : 5777 ≤ v := le_trans (le_trans (by decide : 5777 ≤ 7927) (hP'_props q2 hP).2.1) (Nat.le_of_dvd hvpos hq2d)
              have hu5 : 5777 ≤ u := le_trans hv5 (huv ▸ Nat.le_mul_of_pos_left v (by decide))
              have hbig : 912896 ≤ 2 ^ a * (1783 * u) :=
                le_trans (by decide : 912896 ≤ 2 * (1783 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 1783 hu5))
              exact absurd ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig)) hlt
            · have hv5 : 5777 ≤ v := le_trans (hS5777 q2 hSm).2 (Nat.le_of_dvd hvpos hq2d)
              have hu5 : 5777 ≤ u := le_trans hv5 (huv ▸ Nat.le_mul_of_pos_left v (by decide))
              have hbig : 912896 ≤ 2 ^ a * (1783 * u) :=
                le_trans (by decide : 912896 ≤ 2 * (1783 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 1783 hu5))
              exact absurd ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig)) hlt
          exact Or.inr (by rw [huv, hv1, mul_one])
        rcases hu_case with rfl | rfl
        · rw [mul_one] at hfac'
          have ha_lt9 : a < 9 := by
            by_contra hge9
            have h512 : 512 ≤ 2 ^ a := Nat.le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge9))
            have hbig : 912896 ≤ 2 ^ a * 1783 := Nat.mul_le_mul_right 1783 h512
            exact hlt ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig))
          have ha_ne7 : a ≠ 7 := fun h7 => h228 (by rw [h7] at hfac'; norm_num at hfac'; omega)
          have hok := ok_small_fixed_roots.2.2.1
          simp only [List.all_eq_true, List.mem_range] at hok
          have hbad := hok a ha_lt9
          simp only [beq_iff_eq, ha_ne7, ↓reduceIte, Bool.not_eq_true'] at hbad
          have hreq : 2 ^ a * 1783 - 1 = r0 := by omega
          rw [hreq, hpp.2.2] at hbad; cases hbad
        · have ha_lt9 : a < 9 := by
            by_contra hge9
            have h512 : 512 ≤ 2 ^ a := Nat.le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge9))
            have hbig : 912896 ≤ 2 ^ a * (1783 * 19) := le_trans (by decide : 912896 ≤ 17345024) (Nat.mul_le_mul_right (1783 * 19) h512)
            exact hlt ((by rw [hfac'] at hbig; exact Nat.le_of_succ_le_succ hbig))
          have hok := ok_small_fixed_roots.2.2.2.1
          simp only [List.all_eq_true, List.mem_range] at hok
          have hbad := hok a ha_lt9
          simp only [Bool.not_eq_true'] at hbad
          have hreq : 2 ^ a * (19 * 1783) - 1 = r0 := by omega
          rw [hreq, hpp.2.2] at hbad; cases hbad
      have h1 := (Phi'_le_Phi P' r0).trans (Phi_le_zero 3 r0 (le_trans (by decide : 2 ≤ 7927) hpp.2.1))
      have h2 : (2 : ℚ) / ((r0 : ℚ) - 1) ≤ (4415899 : ℚ) / (SCALE : ℚ) := by
        have hrq : (912895 : ℚ) ≤ r0 := by exact_mod_cast hrge
        rw [div_le_div_iff₀ (by linarith) hsc]; dsimp only [SCALE]; push_cast; linarith
      exact h1.trans h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact div_nonneg (by norm_num) hsc.le

-- Helper 12c: Bound on B19 (no 991, no 1783, at most 1 prime, Phi' ≤ 9110622 / SCALE)
private lemma bound_B19 {n : ℕ} {P' S : Finset ℕ} (hn : n ≠ 0)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    (h19_1 : (2 * n).factorization 19 = 1)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S)
    (B19 : Finset ℕ) (hB : ∀ r ∈ B19, r ∈ P' ∧ 19 ∣ r + 1 ∧ ¬ 991 ∣ r + 1 ∧ ¬ 1783 ∣ r + 1) :
    ∑ r ∈ B19, Phi' P' r ≤ (9110622 : ℚ) / (SCALE : ℚ) := by
  classical
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  by_cases hne : B19.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have heq : B19 = {r0} := by
      ext r; simp only [Finset.mem_singleton]
      exact ⟨fun hr => unique_dvd_succ hn prime_19 h19_1 hP'_dvd (hB r hr).1 (hB r0 hr0).1 (hB r hr).2.1 (hB r0 hr0).2.1,
        fun h => h ▸ hr0⟩
    rw [heq, Finset.sum_singleton]
    obtain ⟨hrP', h19d, hr_no991_raw, hr_no1783_raw⟩ := hB r0 hr0
    have hr_no991 : ∀ _ : Unit, ¬ 991 ∣ r0 + 1 := fun _ => hr_no991_raw
    have hr_no1783 : ∀ _ : Unit, ¬ 1783 ∣ r0 + 1 := fun _ => hr_no1783_raw
    clear hr_no991_raw hr_no1783_raw
    have hpp := hP'_props r0 hrP'
    have hno19sq : ¬ 19 ^ 2 ∣ 2 * n := not_sq_dvd_of_fac_eq_one (mul_ne_zero (by decide) hn) prime_19 h19_1
    clear h19_1
    have hrge : 219525 ≤ r0 := by
      by_contra hlt
      obtain ⟨a, ha_eq⟩ : ∃ x, x = (r0 + 1).factorization 2 := ⟨_, rfl⟩
      obtain ⟨M, hM_eq⟩ : ∃ x, x = ordCompl[2] (r0 + 1) := ⟨_, rfl⟩
      have hfac : 2 ^ a * M = r0 + 1 := ha_eq ▸ hM_eq ▸ Nat.ordProj_mul_ordCompl_eq_self (r0 + 1) 2
      have hModd : ¬ 2 ∣ M := hM_eq ▸ Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r0)
      have hMdvd : M ∣ r0 + 1 := hM_eq ▸ Nat.ordCompl_dvd (r0 + 1) 2
      have heven : 2 ∣ r0 + 1 := by
        clear h19d; obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by have := hpp.2.1; omega); exact ⟨k + 1, by omega⟩
      have ha1 : 1 ≤ a := ha_eq ▸ Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r0) heven
      clear ha_eq hM_eq
      have hcop : Nat.Coprime 19 (2 ^ a) := ((Nat.coprime_two_left.mpr ⟨9, rfl⟩).pow_left a).symm
      obtain ⟨u, hMu⟩ := hcop.dvd_of_dvd_mul_left (hfac.symm ▸ h19d)
      clear h19d hcop heven
      have hupos : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hMu; rw [hMu, mul_zero] at hfac; omega
      have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
      have hfac' : 2 ^ a * (19 * u) = r0 + 1 := hMu ▸ hfac
      have hu1 : u = 1 := by
        by_contra hne1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne1
        have hq2 : q ≠ 2 := fun h => hModd (hMu ▸ dvd_mul_of_dvd_right (h ▸ hqd) 19)
        have hqd' : q ∣ r0 + 1 := (hqd.trans (dvd_mul_left u 19)).trans (hMu ▸ hMdvd)
        rcases hfac_sub r0 hrP' q hqp hq2 hqd' with rfl | rfl | rfl | hP | hSm
        · exact absurd (by
            have hd1 : 19 * 19 ∣ M := hMu ▸ mul_dvd_mul_left 19 hqd
            rw [sq]; exact (hd1.trans hMdvd).trans ((Finset.dvd_prod_of_mem _ hrP').trans hP'_dvd)) hno19sq
        · exact absurd hqd' (hr_no991 ())
        · exact absurd hqd' (hr_no1783 ())
        · have hu5 : 5777 ≤ u := le_trans (by have := (hP'_props q hP).2.1; omega) (Nat.le_of_dvd hupos hqd)
          have hbig : 219526 ≤ 2 ^ a * (19 * u) :=
            le_trans (by decide : 219526 ≤ 2 * (19 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 19 hu5))
          omega
        · have hu5 : 5777 ≤ u := le_trans (hS5777 q hSm).2 (Nat.le_of_dvd hupos hqd)
          have hbig : 219526 ≤ 2 ^ a * (19 * u) :=
            le_trans (by decide : 219526 ≤ 2 * (19 * 5777)) (Nat.mul_le_mul h2a (Nat.mul_le_mul_left 19 hu5))
          omega
      rw [hu1, mul_one] at hfac'
      have ha_lt16 : a < 16 := by
        by_contra hge16
        have h65 : 65536 ≤ 2 ^ a := Nat.le_trans (by decide : 65536 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
        have : 1245184 ≤ 2 ^ a * 19 := Nat.mul_le_mul_right 19 h65
        omega
      have hok := ok_small_fixed_roots.2.2.2.2
      simp only [List.all_eq_true, List.mem_range] at hok
      have hbad := hok a ha_lt16
      simp only [Bool.not_eq_true'] at hbad
      have hreq : 2 ^ a * 19 - 1 = r0 := by omega
      rw [hreq, hpp.2.2] at hbad; cases hbad
    have h1 := (Phi'_le_Phi P' r0).trans (Phi_le_zero 3 r0 (le_trans (by decide : 2 ≤ 7927) hpp.2.1))
    have h2 : (2 : ℚ) / ((r0 : ℚ) - 1) ≤ (9110622 : ℚ) / (SCALE : ℚ) := by
      have hrq : (219525 : ℚ) ≤ r0 := by exact_mod_cast hrge
      rw [div_le_div_iff₀ (by linarith) hsc]; dsimp only [SCALE]; push_cast; linarith
    exact h1.trans h2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact div_nonneg (by norm_num) hsc.le

-- Helper 12d: Bound on B1 (Mersenne r = 2^a - 1, Phi' sum ≤ 194380548 / SCALE)
private lemma bound_B1 {P' : Finset ℕ}
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (B1 : Finset ℕ) (hB1_el : ∀ r ∈ B1, r ∈ P' ∧ ordCompl[2] (r + 1) = 1) :
    ∑ r ∈ B1, Phi' P' r ≤ (194380548 : ℚ) / (SCALE : ℚ) := by
  classical
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  let B1_sm := B1.filter fun r => r ≤ 524287
  let B1_lg := B1.filter fun r => ¬ r ≤ 524287
  have hsp := (Finset.sum_filter_add_sum_filter_not B1 (fun r => r ≤ 524287) (Phi' P')).symm
  have hsm_sub : B1_sm ⊆ ({8191, 131071, 524287} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrB1, hrle⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrP', hM1⟩ := hB1_el r hrB1
    have hpp := hP'_props r hrP'
    let a := (r + 1).factorization 2
    have hfac : 2 ^ a = r + 1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
      rw [hM1, mul_one] at h; exact h
    have ha_lt23 : a < 23 := by
      by_contra hge
      have h23 : 8388608 ≤ 2 ^ a := le_trans (by decide : 8388608 ≤ 2 ^ 23) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hok := ok_small_fixed_roots.1
    simp only [List.all_eq_true, List.mem_range] at hok
    have hbad := hok a ha_lt23
    have hreq : 2 ^ a - 1 = r := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ha13 : a = 13
    · left; rw [ha13] at hfac; norm_num at hfac; omega
    by_cases ha17 : a = 17
    · right; left; rw [ha17] at hfac; norm_num at hfac; omega
    by_cases ha19 : a = 19
    · right; right; rw [ha19] at hfac; norm_num at hfac; omega
    simp only [Bool.or_eq_true, beq_iff_eq, ha13, ha17, ha19, or_self, ↓reduceIte, Bool.not_eq_true'] at hbad
    rw [hreq, hpp.2.2] at hbad; cases hbad
  have hsm_sum : ∑ r ∈ B1_sm, Phi' P' r ≤ (193903710 : ℚ) / (SCALE : ℚ) := by
    calc ∑ r ∈ B1_sm, Phi' P' r
        ≤ ∑ r ∈ ({8191, 131071, 524287} : Finset ℕ), Phi' P' r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsm_sub fun r hr _ => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            exact Phi'_nonneg P' r (by rcases hr with rfl | rfl | rfl <;> decide)
      _ = Phi' P' 8191 + Phi' P' 131071 + Phi' P' 524287 := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
      _ ≤ (phiNat 3 8191 : ℚ) / SCALE + (phiNat 3 131071 : ℚ) / SCALE + (phiNat 3 524287 : ℚ) / SCALE := by
          have h1 := (Phi'_le_Phi P' 8191).trans (Phi_le_phiNat 3 8191 (by decide))
          have h2 := (Phi'_le_Phi P' 131071).trans (Phi_le_phiNat 3 131071 (by decide))
          have h3 := (Phi'_le_Phi P' 524287).trans (Phi_le_phiNat 3 524287 (by decide))
          linarith
      _ ≤ (193903710 : ℚ) / (SCALE : ℚ) := by
          have h1 : (phiNat 3 8191 : ℚ) ≤ 183142735 := nat_cast_le_ofNat ok_fixed_vals.1
          have h2 : (phiNat 3 131071 : ℚ) ≤ 7899482 := nat_cast_le_ofNat ok_fixed_vals.2.1
          have h3 : (phiNat 3 524287 : ℚ) ≤ 2861493 := nat_cast_le_ofNat ok_fixed_vals.2.2.1
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hsc.le
  have hlg_sum : ∑ r ∈ B1_lg, Phi' P' r ≤ (476838 : ℚ) / (SCALE : ℚ) := by
    let I := B1_lg.image fun r => (r + 1).factorization 2
    have hinj : Set.InjOn (fun r => (r + 1).factorization 2) B1_lg := by
      intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      have h1 := Nat.ordProj_mul_ordCompl_eq_self (r1 + 1) 2
      have h2 := Nat.ordProj_mul_ordCompl_eq_self (r2 + 1) 2
      rw [(hB1_el r1 (Finset.mem_filter.mp hr1).1).2, mul_one] at h1
      rw [(hB1_el r2 (Finset.mem_filter.mp hr2).1).2, mul_one] at h2
      rw [heq] at h1; omega
    have hI23 : ∀ a ∈ I, 23 ≤ a := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hrB1, hrgt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrP', hM1⟩ := hB1_el r hrB1
      have hpp := hP'_props r hrP'
      have hfac : 2 ^ (r + 1).factorization 2 = r + 1 := by
        have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
        rw [hM1, mul_one] at h; exact h
      by_contra hlt23
      have hok := ok_small_fixed_roots.1
      simp only [List.all_eq_true, List.mem_range] at hok
      have hbad := hok ((r + 1).factorization 2) (by omega)
      have ha_ne13 : (r + 1).factorization 2 ≠ 13 := fun h => by rw [h] at hfac; norm_num at hfac; omega
      have ha_ne17 : (r + 1).factorization 2 ≠ 17 := fun h => by rw [h] at hfac; norm_num at hfac; omega
      have ha_ne19 : (r + 1).factorization 2 ≠ 19 := fun h => by rw [h] at hfac; norm_num at hfac; omega
      simp only [Bool.or_eq_true, beq_iff_eq, ha_ne13, ha_ne17, ha_ne19, or_self, ↓reduceIte, Bool.not_eq_true'] at hbad
      have hreq : 2 ^ (r + 1).factorization 2 - 1 = r := by omega
      rw [hreq, hpp.2.2] at hbad; cases hbad
    calc ∑ r ∈ B1_lg, Phi' P' r
        ≤ ∑ r ∈ B1_lg, (2 : ℚ) / ((r : ℚ) - 1) := by
          apply Finset.sum_le_sum; intro r hr
          have hpp := hP'_props r (hB1_el r (Finset.mem_filter.mp hr).1).1
          exact (Phi'_le_Phi P' r).trans (Phi_le_zero 3 r (by omega))
      _ = ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (1 : ℚ) - 2) := by
          dsimp only [I]; rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl; intro r hr
          have hfac : 2 ^ (r + 1).factorization 2 = r + 1 := by
            have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
            rw [(hB1_el r (Finset.mem_filter.mp hr).1).2, mul_one] at h; exact h
          have hcast : ((2 : ℚ) ^ (r + 1).factorization 2) = (r : ℚ) + 1 := by exact_mod_cast hfac
          rw [mul_one, hcast]; ring
      _ ≤ (4 : ℚ) / ((2 : ℚ) ^ 23 * (1 : ℚ) - 2) := sum_two_div_pow_tail (by decide) (by decide) I hI23
      _ ≤ (476838 : ℚ) / (SCALE : ℚ) := by norm_num [SCALE]
  have htot : (193903710 : ℚ) / (SCALE : ℚ) + (476838 : ℚ) / (SCALE : ℚ) = (194380548 : ℚ) / (SCALE : ℚ) := by ring
  linarith

-- Helper 12: Combined fixed-root bound
private lemma bucket_fixed_bound {n : ℕ} {P' S : Finset ℕ} (hn : n ≠ 0)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n)
    (h19_1 : (2 * n).factorization 19 = 1)
    (h991_1 : (2 * n).factorization 991 = 1)
    (h1783_1 : (2 * n).factorization 1783 = 1)
    (hS5777 : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S) :
    let R_fixed := P'.filter fun p => 19 ∣ p + 1 ∨ 991 ∣ p + 1 ∨ 1783 ∣ p + 1 ∨ ordCompl[2] (p + 1) = 1
    ∑ r ∈ R_fixed, Phi' P' r ≤ (334064123 : ℚ) / (SCALE : ℚ) := by
  classical
  intro R_fixed
  let B991 := R_fixed.filter fun r => 991 ∣ r + 1
  let B1783 := (R_fixed \ B991).filter fun r => 1783 ∣ r + 1
  let B19 := ((R_fixed \ B991) \ B1783).filter fun r => 19 ∣ r + 1
  let B1 := ((R_fixed \ B991) \ B1783) \ B19
  have hsplit : ∑ r ∈ R_fixed, Phi' P' r =
      (∑ r ∈ B991, Phi' P' r) + (∑ r ∈ B1783, Phi' P' r) +
      (∑ r ∈ B19, Phi' P' r) + (∑ r ∈ B1, Phi' P' r) := by
    have s1 := (Finset.sum_sdiff (Finset.filter_subset (fun r => 991 ∣ r + 1) R_fixed) (f := Phi' P')).symm
    have s2 := (Finset.sum_sdiff (Finset.filter_subset (fun r => 1783 ∣ r + 1) (R_fixed \ B991)) (f := Phi' P')).symm
    have s3 := (Finset.sum_sdiff (Finset.filter_subset (fun r => 19 ∣ r + 1) ((R_fixed \ B991) \ B1783)) (f := Phi' P')).symm
    linarith
  have h1 := bound_B991 hn hP'_props hP'_dvd h991_1 hS5777 hfac_sub B991 (fun r hr =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩)
  have h2 := bound_B1783 hn hP'_props hP'_dvd h19_1 h1783_1 hS5777 hfac_sub B1783 (fun r hr =>
    ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).1,
     (Finset.mem_filter.mp hr).2,
     fun hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
       (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1, hd⟩)⟩)
  have h3 := bound_B19 hn hP'_props hP'_dvd h19_1 hS5777 hfac_sub B19 (fun r hr =>
    ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).1).1,
     (Finset.mem_filter.mp hr).2,
     fun hd => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2
       (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).1, hd⟩),
     fun hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
       (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1, hd⟩)⟩)
  have h4 := bound_B1 hP'_props B1 (fun r hr => by
    have hr1 := (Finset.mem_sdiff.mp hr).1
    have hno19 : ¬ 19 ∣ r + 1 := fun hd => (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hr1, hd⟩)
    have hr2 := (Finset.mem_sdiff.mp hr1).1
    have hno1783 : ¬ 1783 ∣ r + 1 := fun hd => (Finset.mem_sdiff.mp hr1).2 (Finset.mem_filter.mpr ⟨hr2, hd⟩)
    have hr3 := (Finset.mem_sdiff.mp hr2).1
    have hno991 : ¬ 991 ∣ r + 1 := fun hd => (Finset.mem_sdiff.mp hr2).2 (Finset.mem_filter.mpr ⟨hr3, hd⟩)
    obtain ⟨hrP', hdisj⟩ := Finset.mem_filter.mp hr3
    rcases hdisj with h | h | h | h
    · exact absurd h hno19
    · exact absurd h hno991
    · exact absurd h hno1783
    · exact ⟨hrP', h⟩)
  have hsum_num : (126157054 : ℚ) / (SCALE : ℚ) + (4415899 : ℚ) / (SCALE : ℚ) +
      (9110622 : ℚ) / (SCALE : ℚ) + (194380548 : ℚ) / (SCALE : ℚ) = (334064123 : ℚ) / (SCALE : ℚ) := by ring
  linarith

-- Helper 13: Bound on Bucket 4 (S-smooth M with deg ≥ 2)
private lemma bucket_deg2_bound {P' S : Finset ℕ}
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p)
    (hS : ∀ z ∈ S, z.Prime ∧ 5777 ≤ z)
    (hsumS : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 11)
    (R_deg2 : Finset ℕ)
    (hR_deg2 : ∀ r ∈ R_deg2, r ∈ P' ∧ (ordCompl[2] (r + 1)).primeFactors ⊆ S ∧
      ordCompl[2] (r + 1) ≠ 1 ∧ ordCompl[2] (r + 1) ∉ S) :
    ∑ r ∈ R_deg2, Phi' P' r ≤ (100000 : ℚ) / (SCALE : ℚ) := by
  classical
  let Ms := R_deg2.image fun r => ordCompl[2] (r + 1)
  have hfiber : ∑ r ∈ R_deg2, Phi' P' r ≤ ∑ M ∈ Ms, (3 : ℚ) / (M : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => ordCompl[2] (r + 1))
      (fun r hr => Finset.mem_image_of_mem _ hr)]
    apply Finset.sum_le_sum
    intro M hM
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hM
    let fib := R_deg2.filter fun r => ordCompl[2] (r + 1) = ordCompl[2] (r0 + 1)
    let M0 := ordCompl[2] (r0 + 1)
    have hM0_pos : 0 < M0 := Nat.pos_of_ne_zero fun h0 => by
      have h := Nat.ordProj_mul_ordCompl_eq_self (r0 + 1) 2
      dsimp only [M0] at h0; rw [h0, mul_zero] at h; omega
    -- Since M0 ≠ 1 and M0.primeFactors ⊆ S, M0 ≥ 5777!
    have hM0_ge : 5777 ≤ M0 := by
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (hR_deg2 r0 hr0).2.2.1
      have hqS : q ∈ S := (hR_deg2 r0 hr0).2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqd, hM0_pos.ne'⟩)
      exact (hS q hqS).2.trans (Nat.le_of_dvd hM0_pos hqd)
    let I := fib.image fun r => (r + 1).factorization 2
    have hinj : Set.InjOn (fun r => (r + 1).factorization 2) fib := by
      intro r1 hr1 r2 hr2 heq
      have h1 := Nat.ordProj_mul_ordCompl_eq_self (r1 + 1) 2
      have h2 := Nat.ordProj_mul_ordCompl_eq_self (r2 + 1) 2
      dsimp only at heq; rw [(Finset.mem_filter.mp hr1).2, heq] at h1
      rw [(Finset.mem_filter.mp hr2).2] at h2; omega
    -- Bound each term by 2 / (2^a * M0 - 2) ≤ (2.5 / 2^a) / M0, actually use a ≥ 1 => ∑ 2/(2^a*M0 - 2) ≤ 4/(2*M0 - 2) ≤ 3/M0!
    -- Wait: sum_two_div_pow_tail requires a0 ≥ 2! Split a = 1 (gives 2/(2*M0-2)) + a ≥ 2 (gives 4/(4*M0-2))!
    let I1 := I.filter (· = 1)
    let I2 := I.filter (fun a => ¬ a = 1)
    have hI_pos : ∀ a ∈ I, 1 ≤ a := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      have hpp := hP'_props r (hR_deg2 r (Finset.mem_filter.mp hr).1).1
      have heven : 2 ∣ r + 1 := by
        obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hsum_le : ∑ r ∈ fib, Phi' P' r ≤ ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2) := by
      calc ∑ r ∈ fib, Phi' P' r
          ≤ ∑ r ∈ fib, (2 : ℚ) / ((r : ℚ) - 1) := by
            apply Finset.sum_le_sum; intro r hr
            have hpp := hP'_props r (hR_deg2 r (Finset.mem_filter.mp hr).1).1
            exact (Phi'_le_Phi P' r).trans (Phi_le_zero 3 r (by omega))
        _ = ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2) := by
            dsimp only [I]; rw [Finset.sum_image hinj]
            apply Finset.sum_congr rfl; intro r hr
            have hfac := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
            rw [(Finset.mem_filter.mp hr).2] at hfac
            have hcast : (2 : ℚ) ^ (r + 1).factorization 2 * (M0 : ℚ) = (r : ℚ) + 1 := by exact_mod_cast hfac
            rw [hcast]; ring
    have hsp := (Finset.sum_filter_add_sum_filter_not I (· = 1) (fun a => (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2))).symm
    have hM0q : (5777 : ℚ) ≤ M0 := by exact_mod_cast hM0_ge
    have hI1 : ∑ a ∈ I1, (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2) ≤ (2 : ℚ) / (2 * (M0 : ℚ) - 2) := by
      have hsub : I1 ⊆ {1} := fun a ha => Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
      calc ∑ a ∈ I1, _ ≤ ∑ a ∈ ({1} : Finset ℕ), (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => by
              rw [Finset.mem_singleton.mp ha]; norm_num; exact div_nonneg (by norm_num) (by linarith)
        _ = (2 : ℚ) / (2 * (M0 : ℚ) - 2) := by simp
    have hI2 : ∑ a ∈ I2, (2 : ℚ) / ((2 : ℚ) ^ a * (M0 : ℚ) - 2) ≤ (4 : ℚ) / (4 * (M0 : ℚ) - 2) := by
      have hge2 : ∀ a ∈ I2, 2 ≤ a := fun a ha => by
        have h1 := hI_pos a (Finset.mem_filter.mp ha).1
        have hne1 := (Finset.mem_filter.mp ha).2; omega
      have h := sum_two_div_pow_tail hM0_pos (by decide : 2 ≤ 2) I2 hge2; norm_num at h; exact h
    have hcomb : (2 : ℚ) / (2 * (M0 : ℚ) - 2) + (4 : ℚ) / (4 * (M0 : ℚ) - 2) ≤ (3 : ℚ) / (M0 : ℚ) := by
      have h1 : (2 : ℚ) / (2 * (M0 : ℚ) - 2) ≤ (3 / 2 : ℚ) / (M0 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h2 : (4 : ℚ) / (4 * (M0 : ℚ) - 2) ≤ (3 / 2 : ℚ) / (M0 : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h3 : (3 / 2 : ℚ) / (M0 : ℚ) + (3 / 2 : ℚ) / (M0 : ℚ) = (3 : ℚ) / (M0 : ℚ) := by ring
      linarith
    linarith
  have hMs_prop : ∀ M ∈ Ms, 0 < M ∧ M.primeFactors ⊆ S ∧ M ≠ 1 ∧ M ∉ S := by
    intro M hM
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hM
    have h := hR_deg2 r hr
    have hpos : 0 < ordCompl[2] (r + 1) := Nat.pos_of_ne_zero fun h0 => by
      have hf := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2; rw [h0, mul_zero] at hf; omega
    exact ⟨hpos, h.2.1, h.2.2.1, h.2.2.2⟩
  have hrec := smooth_recip_deg_ge_two (fun z hz => ⟨(hS z hz).1, by have := (hS z hz).2; omega⟩) Ms hMs_prop
  set T := ∑ z ∈ S, (1 : ℚ) / (z : ℚ)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hT_lt1 : T < 1 := by linarith
  have hprod_le : ∏ z ∈ S, (1 - 1 / (z : ℚ))⁻¹ ≤ (1 - T)⁻¹ := by
    apply prod_one_sub_inv_le S (fun z => 1 / (z : ℚ)) (fun _ _ => by positivity)
    · intro z hz; have hz2 : (5777 : ℚ) ≤ z := by exact_mod_cast (hS z hz).2
      rw [div_lt_one (by linarith)]; linarith
    · exact hT_lt1
  have hT_sq : (1 - T)⁻¹ - 1 - T ≤ (100000 : ℚ) / (3 * (SCALE : ℚ)) := by
    have h1 : (1 - T)⁻¹ - 1 - T = T ^ 2 / (1 - T) := by field_simp [show 1 - T ≠ 0 by linarith]; ring
    rw [h1, div_le_iff₀ (by linarith)]
    have hT_le : T ≤ (4 / 2097 : ℚ) / 11 := hsumS
    have hT2 : T ^ 2 ≤ ((4 / 2097 : ℚ) / 11) ^ 2 := by nlinarith
    have h1m : (1 : ℚ) - (4 / 2097 : ℚ) / 11 ≤ 1 - T := by linarith
    have hnum : ((4 / 2097 : ℚ) / 11) ^ 2 ≤ (100000 : ℚ) / (3 * (SCALE : ℚ)) * (1 - (4 / 2097 : ℚ) / 11) := by
      norm_num [SCALE]
    nlinarith
  have hsum_3 : ∑ M ∈ Ms, (3 : ℚ) / (M : ℚ) = 3 * ∑ M ∈ Ms, (1 : ℚ) / (M : ℚ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro M _; ring
  have hfinal : 3 * ((100000 : ℚ) / (3 * (SCALE : ℚ))) = (100000 : ℚ) / (SCALE : ℚ) := by ring
  linarith

-- Helper 14: Per-z contribution bound (both mod-105 universal bound 1254/1000/z AND exact uNat/uNatSkip!)
private lemma bucket_z_mod105_bound {P' : Finset ℕ} {z : ℕ}
    (hzp : z.Prime) (hz5777 : 5777 ≤ z)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (R_z : Finset ℕ) (hRz : ∀ r ∈ R_z, r ∈ P' ∧ ordCompl[2] (r + 1) = z) :
    (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ R_z, Phi' P' r ≤
      (if z % 3 = 1 then (1254 / 1000 : ℚ) else (75 / 100 : ℚ)) / (z : ℚ) := by
  classical
  have hz3_ne0 : z % 3 ≠ 0 := prime_ge_1899_no_small_dvd hzp (by omega) (by decide) (by decide)
  have hz5_ne0 : z % 5 ≠ 0 := prime_ge_1899_no_small_dvd hzp (by omega) (by decide) (by decide)
  have hz7_ne0 : z % 7 ≠ 0 := prime_ge_1899_no_small_dvd hzp (by omega) (by decide) (by decide)
  have hzq : (5777 : ℚ) ≤ z := by exact_mod_cast hz5777
  -- Inject R_z into exponent set I
  let I := R_z.image fun r => (r + 1).factorization 2
  have hinj : Set.InjOn (fun r => (r + 1).factorization 2) R_z := by
    intro r1 hr1 r2 hr2 heq
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (r1 + 1) 2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (r2 + 1) 2
    dsimp only at heq; rw [(hRz r1 hr1).2, heq] at h1; rw [(hRz r2 hr2).2] at h2; omega
  have hI_prop : ∀ a ∈ I, 1 ≤ a ∧ fermatValid (2 ^ a * z - 1) = true ∧
      ((z % 3 = 1 → a % 2 = 1) ∧ (z % 3 = 2 → a % 2 = 0)) := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    have hpp := hP'_props r (hRz r hr).1
    have hfac : 2 ^ (r + 1).factorization 2 * z = r + 1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2; rw [(hRz r hr).2] at h; exact h
    have heven : 2 ∣ r + 1 := by
      obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
    have ha1 : 1 ≤ (r + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hreq : 2 ^ (r + 1).factorization 2 * z - 1 = r := by omega
    have hfv : fermatValid (2 ^ (r + 1).factorization 2 * z - 1) = true := hreq.symm ▸ hpp.2.2
    have hr3 : r % 3 = 1 := by
      have hv := hpp.2.2
      simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
      have h1 := hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have h2 := hv.1.1.1.1.1.1.2
      omega
    have hpar : (z % 3 = 1 → (r + 1).factorization 2 % 2 = 1) ∧ (z % 3 = 2 → (r + 1).factorization 2 % 2 = 0) := by
      constructor
      · intro hz1; by_contra hev
        obtain ⟨k, hk⟩ : ∃ k, (r + 1).factorization 2 = 2 * k := ⟨(r + 1).factorization 2 / 2, by omega⟩
        have h2m : 2 ^ (r + 1).factorization 2 % 3 = 1 := by rw [hk, pow_mul, Nat.pow_mod]; norm_num
        have hm : (r + 1) % 3 = 1 := by rw [← hfac, Nat.mul_mod, h2m, hz1]
        omega
      · intro hz2; by_contra hodd
        obtain ⟨k, hk⟩ : ∃ k, (r + 1).factorization 2 = 2 * k + 1 := ⟨(r + 1).factorization 2 / 2, by omega⟩
        have h2m : 2 ^ (r + 1).factorization 2 % 3 = 2 := by rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have hm : (r + 1) % 3 = 1 := by rw [← hfac, Nat.mul_mod, h2m, hz2]
        omega
    exact ⟨ha1, hfv, hpar⟩
  have hsum_I : ∑ r ∈ R_z, Phi' P' r ≤ ∑ a ∈ I, Phi 3 (2 ^ a * z - 1) := by
    calc ∑ r ∈ R_z, Phi' P' r
        ≤ ∑ r ∈ R_z, Phi 3 r := Finset.sum_le_sum fun r _ => Phi'_le_Phi P' r
      _ = ∑ a ∈ I, Phi 3 (2 ^ a * z - 1) := by
          dsimp only [I]; rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl; intro r hr
          have hfac := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
          rw [(hRz r hr).2] at hfac
          congr 1; omega
  by_cases hz1 : z % 3 = 1
  · -- Split I into a ≤ 11 (subset of rootExps) and a ≥ 13 (odd tail)
    let I_sm := I.filter (· ≤ 11)
    let I_lg := I.filter (fun a => ¬ a ≤ 11)
    have hsp : ∑ a ∈ I, Phi 3 (2 ^ a * z - 1) =
        ∑ a ∈ I_sm, Phi 3 (2 ^ a * z - 1) + ∑ a ∈ I_lg, Phi 3 (2 ^ a * z - 1) :=
      (Finset.sum_filter_add_sum_filter_not I (· ≤ 11) _).symm
    have hIsm_sub : I_sm ⊆ rootExps.toFinset := by
      intro a ha
      obtain ⟨haI, hale⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, _, hpar⟩ := hI_prop a haI
      have hodd := hpar.1 hz1
      rw [List.mem_toFinset]
      simp only [rootExps, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hsm_le : ∑ a ∈ I_sm, Phi 3 (2 ^ a * z - 1) ≤
        (rootExps.map fun a =>
          let nr := (2 ^ a * (z % 105) + 104) % 105
          if okMod nr then phiMod 3 nr / (2 : ℚ) ^ a else 0).sum / ((z : ℚ) - 2) := by
      rw [← List.sum_toFinset _ (by decide : rootExps.Nodup), Finset.sum_div]
      calc ∑ a ∈ I_sm, Phi 3 (2 ^ a * z - 1)
          ≤ ∑ a ∈ I_sm, (if okMod ((2 ^ a * (z % 105) + 104) % 105) then
              phiMod 3 ((2 ^ a * (z % 105) + 104) % 105) / (2 : ℚ) ^ a else 0) / ((z : ℚ) - 2) := by
            apply Finset.sum_le_sum; intro a ha
            obtain ⟨ha1, hfv, _⟩ := hI_prop a (Finset.mem_filter.mp ha).1
            have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
            have hmod : (2 ^ a * z - 1) % 105 = (2 ^ a * (z % 105) + 104) % 105 := by
              have h1 : 1 ≤ 2 ^ a * z := by nlinarith
              have h2 : 2 ^ a * z % 105 = 2 ^ a * (z % 105) % 105 := by
                rw [Nat.mul_mod, Nat.mul_mod (2 ^ a) (z % 105), Nat.mod_mod]
              omega
            have hok : okMod ((2 ^ a * (z % 105) + 104) % 105) = true := hmod ▸ okMod_of_fermatValid hfv
            rw [if_pos hok]
            have hle := Phi_le_phiMod 3 (2 ^ a * z - 1) (by have h11 : 11554 ≤ 2 ^ a * z := (by nlinarith); omega)
            rw [hmod] at hle
            have hq2 : (2 : ℚ) ^ a * ((z : ℚ) - 2) ≤ ((2 ^ a * z - 1 : ℕ) : ℚ) - 2 := by
              have hge1 : 1 ≤ 2 ^ a * z := by nlinarith
              have hcast : ((2 ^ a * z - 1 : ℕ) : ℚ) = (2 : ℚ) ^ a * (z : ℚ) - 1 := by
                rw [Nat.cast_sub hge1]; push_cast; rfl
              have h2aq : (2 : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast h2a
              rw [hcast]; linarith
            exact hle.trans (by rw [div_div]; exact div_le_div_of_nonneg_left (phiMod_nonneg 3 _) (mul_pos (by positivity) (by linarith)) hq2)
        _ ≤ ∑ a ∈ rootExps.toFinset, (if okMod ((2 ^ a * (z % 105) + 104) % 105) then
              phiMod 3 ((2 ^ a * (z % 105) + 104) % 105) / (2 : ℚ) ^ a else 0) / ((z : ℚ) - 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hIsm_sub
            intro a _ _; split_ifs
            · exact div_nonneg (div_nonneg (phiMod_nonneg 3 _) (by positivity)) (by linarith)
            · exact div_nonneg le_rfl (by linarith)
    have hlg_le : ∑ a ∈ I_lg, Phi 3 (2 ^ a * z - 1) ≤ (3 / 8192 : ℚ) / ((z : ℚ) - 2) := by
      have hIlg_prop : ∀ a ∈ I_lg, 13 ≤ a ∧ a % 2 = 1 := by
        intro a ha
        obtain ⟨haI, hgt⟩ := Finset.mem_filter.mp ha
        have hodd := (hI_prop a haI).2.2.1 hz1
        omega
      calc ∑ a ∈ I_lg, Phi 3 (2 ^ a * z - 1)
          ≤ ∑ a ∈ I_lg, (2 : ℚ) / ((2 : ℚ) ^ a * (z : ℚ) - 2) := by
            apply Finset.sum_le_sum; intro a ha
            have ha13 := (hIlg_prop a ha).1
            have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
            have h1 := Phi_le_zero 3 (2 ^ a * z - 1) (by have h4 : 4 ≤ 2 ^ a * z := (by nlinarith); omega)
            have hcast : ((2 ^ a * z - 1 : ℕ) : ℚ) - 1 = (2 : ℚ) ^ a * (z : ℚ) - 2 := by
              have hge1 : 1 ≤ 2 ^ a * z := by nlinarith
              rw [Nat.cast_sub hge1]; push_cast; ring
            rwa [hcast] at h1
        _ ≤ (8 / 3 : ℚ) / ((2 : ℚ) ^ 13 * (z : ℚ) - 2) :=
            sum_two_div_pow_step2 (by omega) (by decide : 2 ≤ 13) (by decide) I_lg hIlg_prop
        _ ≤ (3 / 8192 : ℚ) / ((z : ℚ) - 2) := by
            rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have huMod_le : uMod (z % 105) ≤ 12525 / 10000 := by
      have h := ok_uMod
      simp only [List.all_eq_true, List.mem_range] at h
      have hz105 := h (z % 105) (Nat.mod_lt z (by decide))
      have hcond : ((z % 105) % 3 == 1 && (z % 105) % 5 != 0 && (z % 105) % 7 != 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]; omega
      rw [if_pos hcond, decide_eq_true_eq] at hz105
      exact hz105
    have hcomb : ∑ a ∈ I, Phi 3 (2 ^ a * z - 1) ≤ (12525 / 10000 : ℚ) / ((z : ℚ) - 2) := by
      have h1 : (rootExps.map fun a =>
          let nr := (2 ^ a * (z % 105) + 104) % 105
          if okMod nr then phiMod 3 nr / (2 : ℚ) ^ a else 0).sum / ((z : ℚ) - 2) +
          (3 / 8192 : ℚ) / ((z : ℚ) - 2) = uMod (z % 105) / ((z : ℚ) - 2) := by
        dsimp only [uMod]; rw [add_div]
      have h2 : uMod (z % 105) / ((z : ℚ) - 2) ≤ (12525 / 10000 : ℚ) / ((z : ℚ) - 2) :=
        div_le_div_of_nonneg_right huMod_le (by linarith)
      linarith
    have halg : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + (12525 / 10000 : ℚ) / ((z : ℚ) - 2) ≤ (1254 / 1000 : ℚ) / (z : ℚ) := by
      have h1 : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) ≤ (1 / 5777 : ℚ) / (z : ℚ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have h2 : (12525 / 10000 : ℚ) / ((z : ℚ) - 2) ≤ (1253 / 1000 : ℚ) / (z : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h3 : (1 / 5777 : ℚ) + 1253 / 1000 ≤ 1254 / 1000 := by norm_num
      have h4 : ((1 / 5777 : ℚ) + 1253 / 1000) / (z : ℚ) ≤ (1254 / 1000 : ℚ) / (z : ℚ) :=
        div_le_div_of_nonneg_right h3 (by linarith)
      rw [add_div] at h4; linarith
    rw [if_pos hz1]; linarith
  · -- z % 3 = 2: ONLY even a ≥ 2!
    have hz2 : z % 3 = 2 := by omega
    have hIev : ∀ a ∈ I, 2 ≤ a ∧ a % 2 = 0 := by
      intro a ha
      obtain ⟨ha1, _, hpar⟩ := hI_prop a ha
      have hev := hpar.2 hz2
      omega
    have hsum_ev : ∑ a ∈ I, Phi 3 (2 ^ a * z - 1) ≤ (8 / 3 : ℚ) / (4 * (z : ℚ) - 2) := by
      calc ∑ a ∈ I, Phi 3 (2 ^ a * z - 1)
          ≤ ∑ a ∈ I, (2 : ℚ) / ((2 : ℚ) ^ a * (z : ℚ) - 2) := by
            apply Finset.sum_le_sum; intro a ha
            have ha2 := (hIev a ha).1
            have h2a : 4 ≤ 2 ^ a := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
            have h1 := Phi_le_zero 3 (2 ^ a * z - 1) (by have h4 : 4 ≤ 2 ^ a * z := (by nlinarith); omega)
            have hcast : ((2 ^ a * z - 1 : ℕ) : ℚ) - 1 = (2 : ℚ) ^ a * (z : ℚ) - 2 := by
              have hge1 : 1 ≤ 2 ^ a * z := by nlinarith
              rw [Nat.cast_sub hge1]; push_cast; ring
            rwa [hcast] at h1
        _ ≤ (8 / 3 : ℚ) / ((2 : ℚ) ^ 2 * (z : ℚ) - 2) :=
            sum_two_div_pow_step2 (by omega) (by decide : 2 ≤ 2) (by decide) I hIev
        _ = (8 / 3 : ℚ) / (4 * (z : ℚ) - 2) := by norm_num
    have halg : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + (8 / 3 : ℚ) / (4 * (z : ℚ) - 2) ≤ (75 / 100 : ℚ) / (z : ℚ) := by
      have h1 : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) ≤ (1 / 100 : ℚ) / (z : ℚ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have h2 : (8 / 3 : ℚ) / (4 * (z : ℚ) - 2) ≤ (7 / 10 : ℚ) / (z : ℚ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h3 : (1 / 100 : ℚ) / (z : ℚ) + (7 / 10 : ℚ) / (z : ℚ) ≤ (75 / 100 : ℚ) / (z : ℚ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    rw [if_neg hz1]; linarith

-- Helper 15: Per-z exact uNat / uNatSkip bound for z % 3 = 1
private lemma bucket_z_uNat_bound {P' : Finset ℕ} {z : ℕ}
    (_hzp : z.Prime) (hz5777 : 5777 ≤ z) (hz1 : z % 3 = 1)
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true)
    (R_z : Finset ℕ) (hRz : ∀ r ∈ R_z, r ∈ P' ∧ ordCompl[2] (r + 1) = z) :
    ((1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ R_z, Phi' P' r ≤ (uNat z : ℚ) / (SCALE : ℚ)) ∧
    ((isSpecial7 z = true ∧ ¬ (2 * z - 1 ∈ P' ∧ 4 * z - 3 ∈ P' ∧ 8 * z - 1 ∈ P')) →
      (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ R_z, Phi' P' r ≤ (uNatSkip z : ℚ) / (SCALE : ℚ)) := by
  classical
  have hzq : (5777 : ℚ) ≤ z := by exact_mod_cast hz5777
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  let I := R_z.image fun r => (r + 1).factorization 2
  have hinj : Set.InjOn (fun r => (r + 1).factorization 2) R_z := by
    intro r1 hr1 r2 hr2 heq
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (r1 + 1) 2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (r2 + 1) 2
    dsimp only at heq; rw [(hRz r1 hr1).2, heq] at h1; rw [(hRz r2 hr2).2] at h2; omega
  have hI_prop : ∀ a ∈ I, 1 ≤ a ∧ a % 2 = 1 ∧ 2 ^ a * z - 1 ∈ P' ∧ fermatValid (2 ^ a * z - 1) = true := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    have hrP' := (hRz r hr).1
    have hpp := hP'_props r hrP'
    have hfac : 2 ^ (r + 1).factorization 2 * z = r + 1 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2; rw [(hRz r hr).2] at h; exact h
    have heven : 2 ∣ r + 1 := by
      obtain ⟨k, hk⟩ := hpp.1.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
    have ha1 : 1 ≤ (r + 1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hreq : 2 ^ (r + 1).factorization 2 * z - 1 = r := by omega
    have hr3 : r % 3 = 1 := by
      have hv := hpp.2.2
      simp only [fermatValid, Bool.and_eq_true, bne_iff_ne, ne_eq] at hv
      have h1 := hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have h2 := hv.1.1.1.1.1.1.2
      omega
    have hodd : (r + 1).factorization 2 % 2 = 1 := by
      by_contra hev
      obtain ⟨k, hk⟩ : ∃ k, (r + 1).factorization 2 = 2 * k := ⟨(r + 1).factorization 2 / 2, by omega⟩
      have h2m : 2 ^ (r + 1).factorization 2 % 3 = 1 := by rw [hk, pow_mul, Nat.pow_mod]; norm_num
      have hm : (r + 1) % 3 = 1 := by rw [← hfac, Nat.mul_mod, h2m, hz1]
      omega
    exact ⟨ha1, hodd, hreq.symm ▸ hrP', hreq.symm ▸ hpp.2.2⟩
  have hrew : ∑ r ∈ R_z, Phi' P' r = ∑ a ∈ I, Phi' P' (2 ^ a * z - 1) := by
    dsimp only [I]; rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro r hr
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    rw [(hRz r hr).2] at hfac; congr 1; omega
  let I_sm := I.filter (· ≤ 11)
  let I_lg := I.filter (fun a => ¬ a ≤ 11)
  have hsp : ∑ a ∈ I, Phi' P' (2 ^ a * z - 1) =
      ∑ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) + ∑ a ∈ I_lg, Phi' P' (2 ^ a * z - 1) :=
    (Finset.sum_filter_add_sum_filter_not I (· ≤ 11) _).symm
  have hIsm_sub : I_sm ⊆ rootExps.toFinset := by
    intro a ha
    obtain ⟨haI, hale⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, hodd, _, _⟩ := hI_prop a haI
    rw [List.mem_toFinset]
    simp only [rootExps, List.mem_cons, List.not_mem_nil, or_false]; omega
  -- Common v0 and tail bounds
  have hv0 : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) ≤ (cdiv SCALE (z * z + 1) : ℚ) / (SCALE : ℚ) := by
    have hcast : (z : ℚ) ^ 2 + 1 = ((z * z + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]; simpa using div_le_cdiv_div_scale (k := 1) (b := z * z + 1) (by omega)
  have htail : ∑ a ∈ I_lg, Phi' P' (2 ^ a * z - 1) ≤ (cdiv (3 * SCALE) (8192 * z) : ℚ) / (SCALE : ℚ) := by
    have hIlg_prop : ∀ a ∈ I_lg, 13 ≤ a ∧ a % 2 = 1 := fun a ha => by
      obtain ⟨haI, hgt⟩ := Finset.mem_filter.mp ha; exact ⟨by have := (hI_prop a haI).2.1; omega, (hI_prop a haI).2.1⟩
    calc ∑ a ∈ I_lg, Phi' P' (2 ^ a * z - 1)
        ≤ ∑ a ∈ I_lg, (2 : ℚ) / ((2 : ℚ) ^ a * (z : ℚ) - 2) := by
          apply Finset.sum_le_sum; intro a ha
          have ha13 := (hIlg_prop a ha).1
          have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have h1 := (Phi'_le_Phi P' _).trans (Phi_le_zero 3 (2 ^ a * z - 1) (by have h4 : 4 ≤ 2 ^ a * z := (by nlinarith); omega))
          have hcast : ((2 ^ a * z - 1 : ℕ) : ℚ) - 1 = (2 : ℚ) ^ a * (z : ℚ) - 2 := by
            have hge1 : 1 ≤ 2 ^ a * z := by nlinarith
            rw [Nat.cast_sub hge1]; push_cast; ring
          rwa [hcast] at h1
      _ ≤ (8 / 3 : ℚ) / ((2 : ℚ) ^ 13 * (z : ℚ) - 2) :=
          sum_two_div_pow_step2 (by omega) (by decide : 2 ≤ 13) (by decide) I_lg hIlg_prop
      _ ≤ (3 : ℚ) / ((8192 * z : ℕ) : ℚ) := by
          push_cast; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      _ ≤ (cdiv (3 * SCALE) (8192 * z) : ℚ) / (SCALE : ℚ) :=
          div_le_cdiv_div_scale (k := 3) (b := 8192 * z) (by omega)
  have hterm_le : ∀ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) ≤
      ((if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0 : ℕ) : ℚ) / (SCALE : ℚ) := by
    intro a ha
    obtain ⟨ha1, _, _, hfv⟩ := hI_prop a (Finset.mem_filter.mp ha).1
    have h2a : 2 ≤ 2 ^ a := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
    rw [if_pos hfv]
    exact (Phi'_le_Phi P' _).trans (Phi_le_phiNat 3 _ (by have h4 : 4 ≤ 2 ^ a * z := (by nlinarith); omega))
  constructor
  · -- Part 1: uNat z
    have hsm : ∑ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) ≤
        (((rootExps.map fun a => if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0).sum : ℕ) : ℚ) / (SCALE : ℚ) := by
      have hcast_sum : (((rootExps.map fun a => if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0).sum : ℕ) : ℚ) / (SCALE : ℚ) =
          ∑ a ∈ rootExps.toFinset, ((if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0 : ℕ) : ℚ) / (SCALE : ℚ) := by
        rw [← Finset.sum_div, ← List.sum_toFinset _ (by decide : rootExps.Nodup)]
        push_cast; rfl
      rw [hcast_sum]
      exact (Finset.sum_le_sum hterm_le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hIsm_sub fun _ _ _ => by positivity)
    dsimp only [uNat]; rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith only [hrew, hsp, hv0, htail, hsm]
  · -- Part 2: uNatSkip z when z ∈ special7 and ¬ (2z-1 ∈ P' ∧ 4z-3 ∈ P' ∧ 8z-1 ∈ P')
    rintro ⟨hs7, hnot3⟩
    let restL : List ℕ := [5, 7, 9, 11]
    have hrest_bnd : ∀ S_sub : Finset ℕ, S_sub ⊆ restL.toFinset → S_sub ⊆ I_sm →
        ∑ a ∈ S_sub, Phi' P' (2 ^ a * z - 1) ≤
        (((restL.map fun a => if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0).sum : ℕ) : ℚ) / (SCALE : ℚ) := by
      intro S_sub hsubR hsubI
      have hcast_sum : (((restL.map fun a => if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0).sum : ℕ) : ℚ) / (SCALE : ℚ) =
          ∑ a ∈ restL.toFinset, ((if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0 : ℕ) : ℚ) / (SCALE : ℚ) := by
        rw [← Finset.sum_div, ← List.sum_toFinset _ (by decide : restL.Nodup)]
        push_cast; rfl
      rw [hcast_sum]
      exact (Finset.sum_le_sum fun a ha => hterm_le a (hsubI ha)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsubR fun _ _ _ => div_nonneg (Nat.cast_nonneg _) hsc.le)
    -- Opaque locals so Lean never unfolds phiNat during arithmetic!
    obtain ⟨v0, hv0_def⟩ : ∃ x, x = cdiv SCALE (z * z + 1) := ⟨_, rfl⟩
    obtain ⟨tl, htl_def⟩ : ∃ x, x = cdiv (3 * SCALE) (8192 * z) := ⟨_, rfl⟩
    obtain ⟨t1, ht1_def⟩ : ∃ x, x = (if fermatValid (2 * z - 1) then phiNat 3 (2 * z - 1) else 0) := ⟨_, rfl⟩
    obtain ⟨t1n, ht1n_def⟩ : ∃ x, x = (if fermatValid (2 * z - 1) then phiNo2Nat 2 (2 * z - 1) else 0) := ⟨_, rfl⟩
    obtain ⟨t3, ht3_def⟩ : ∃ x, x = (if fermatValid (8 * z - 1) then phiNat 3 (8 * z - 1) else 0) := ⟨_, rfl⟩
    obtain ⟨rs, hrs_def⟩ : ∃ x, x = (restL.map fun a => if fermatValid (2 ^ a * z - 1) then phiNat 3 (2 ^ a * z - 1) else 0).sum := ⟨_, rfl⟩
    have huSkip_eq : uNatSkip z = max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) := by
      dsimp only [uNatSkip]; rw [hv0_def, htl_def, ht1_def, ht1n_def, ht3_def, hrs_def]
    rw [huSkip_eq]
    have hv0' : (1 : ℚ) / ((z : ℚ) ^ 2 + 1) ≤ (v0 : ℚ) / (SCALE : ℚ) := hv0_def ▸ hv0
    have htail' : ∑ a ∈ I_lg, Phi' P' (2 ^ a * z - 1) ≤ (tl : ℚ) / (SCALE : ℚ) := htl_def ▸ htail
    by_cases hno1 : 2 * z - 1 ∉ P'
    · -- 1 ∉ I_sm!
      have h1not : 1 ∉ I_sm := fun h => hno1 (by simpa using (hI_prop 1 (Finset.mem_filter.mp h).1).2.2.1)
      have hsub : I_sm ⊆ insert 3 restL.toFinset := by
        intro a ha
        have hm := hIsm_sub ha
        rw [List.mem_toFinset] at hm; simp only [rootExps, List.mem_cons, List.not_mem_nil, or_false] at hm
        have ha1 : a ≠ 1 := fun h => h1not (h ▸ ha)
        simp only [Finset.mem_insert, List.mem_toFinset, restL, List.mem_cons, List.not_mem_nil, or_false]; omega
      have hsm_le : ∑ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) ≤ (t3 : ℚ) / (SCALE : ℚ) + (rs : ℚ) / (SCALE : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not I_sm (· = 3)]
        have hA : ∑ a ∈ I_sm.filter (· = 3), Phi' P' (2 ^ a * z - 1) ≤ (t3 : ℚ) / (SCALE : ℚ) := by
          by_cases h3in : 3 ∈ I_sm
          · have : I_sm.filter (· = 3) = {3} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ h3in, h⟩⟩
            rw [this, Finset.sum_singleton, ht3_def]; simpa using hterm_le 3 h3in
          · have : I_sm.filter (· = 3) = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha h3 => h3in (h3 ▸ ha)
            rw [this, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hsc.le
        have hB : ∑ a ∈ I_sm.filter (fun x => ¬ x = 3), Phi' P' (2 ^ a * z - 1) ≤ (rs : ℚ) / (SCALE : ℚ) :=
          hrs_def ▸ hrest_bnd (I_sm.filter (fun x => ¬ x = 3)) (fun a ha => by
            obtain ⟨haI, ha3⟩ := Finset.mem_filter.mp ha
            exact (Finset.mem_insert.mp (hsub haI)).resolve_left ha3) (Finset.filter_subset _ _)
        linarith only [hA, hB]
      have hmax : (v0 + t3 + rs + tl : ℕ) ≤ max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) := le_max_left _ _
      have hmaxq : ((v0 + t3 + rs + tl : ℕ) : ℚ) / SCALE ≤
          ((max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) : ℕ) : ℚ) / SCALE :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmax) hsc.le
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div] at hmaxq
      linarith only [hrew, hsp, hv0', htail', hsm_le, hmaxq]
    push Not at hno1
    by_cases hno3 : 8 * z - 1 ∉ P'
    · -- 3 ∉ I_sm!
      have h3not : 3 ∉ I_sm := fun h => hno3 (by simpa using (hI_prop 3 (Finset.mem_filter.mp h).1).2.2.1)
      have hsub : I_sm ⊆ insert 1 restL.toFinset := by
        intro a ha
        have hm := hIsm_sub ha
        rw [List.mem_toFinset] at hm; simp only [rootExps, List.mem_cons, List.not_mem_nil, or_false] at hm
        have ha3 : a ≠ 3 := fun h => h3not (h ▸ ha)
        simp only [Finset.mem_insert, List.mem_toFinset, restL, List.mem_cons, List.not_mem_nil, or_false]; omega
      have hsm_le : ∑ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) ≤ (t1 : ℚ) / (SCALE : ℚ) + (rs : ℚ) / (SCALE : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not I_sm (· = 1)]
        have hA : ∑ a ∈ I_sm.filter (· = 1), Phi' P' (2 ^ a * z - 1) ≤ (t1 : ℚ) / (SCALE : ℚ) := by
          by_cases h1in : 1 ∈ I_sm
          · have : I_sm.filter (· = 1) = {1} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ h1in, h⟩⟩
            rw [this, Finset.sum_singleton, ht1_def]; simpa using hterm_le 1 h1in
          · have : I_sm.filter (· = 1) = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha h1 => h1in (h1 ▸ ha)
            rw [this, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hsc.le
        have hB : ∑ a ∈ I_sm.filter (fun x => ¬ x = 1), Phi' P' (2 ^ a * z - 1) ≤ (rs : ℚ) / (SCALE : ℚ) :=
          hrs_def ▸ hrest_bnd (I_sm.filter (fun x => ¬ x = 1)) (fun a ha => by
            obtain ⟨haI, ha1⟩ := Finset.mem_filter.mp ha
            exact (Finset.mem_insert.mp (hsub haI)).resolve_left ha1) (Finset.filter_subset _ _)
        linarith only [hA, hB]
      have hmax : (v0 + t1 + rs + tl : ℕ) ≤ max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmaxq : ((v0 + t1 + rs + tl : ℕ) : ℚ) / SCALE ≤
          ((max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) : ℕ) : ℚ) / SCALE :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmax) hsc.le
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div] at hmaxq
      linarith only [hrew, hsp, hv0', htail', hsm_le, hmaxq]
    push Not at hno3
    -- Otherwise 4 * z - 3 ∉ P' => Phi' P' (2 * z - 1) = PhiNo2 2 (2 * z - 1) ≤ t1n / SCALE!
    have hno43 : 4 * z - 3 ∉ P' := fun h => hnot3 ⟨hno1, h, hno3⟩
    have hsm_le : ∑ a ∈ I_sm, Phi' P' (2 ^ a * z - 1) ≤ (t1n : ℚ) / (SCALE : ℚ) + (t3 : ℚ) / (SCALE : ℚ) + (rs : ℚ) / (SCALE : ℚ) := by
      let S1 := I_sm.filter (· = 1)
      let Snot1 := I_sm.filter (fun x => ¬ x = 1)
      let S3 := Snot1.filter (· = 3)
      let SR := Snot1.filter (fun x => ¬ x = 3)
      have hsp1 := (Finset.sum_filter_add_sum_filter_not I_sm (· = 1) (fun a => Phi' P' (2 ^ a * z - 1))).symm
      have hsp2 := (Finset.sum_filter_add_sum_filter_not Snot1 (· = 3) (fun a => Phi' P' (2 ^ a * z - 1))).symm
      have hA : ∑ a ∈ S1, Phi' P' (2 ^ a * z - 1) ≤ (t1n : ℚ) / (SCALE : ℚ) := by
        by_cases h1in : 1 ∈ I_sm
        · have : S1 = {1} := by
            ext a; simp only [S1, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ h1in, h⟩⟩
          rw [this, Finset.sum_singleton, pow_one]
          have hfv1 : fermatValid (2 * z - 1) = true := by simpa using (hI_prop 1 (Finset.mem_filter.mp h1in).1).2.2.2
          have hPhi'_eq : Phi' P' (2 * z - 1) = PhiNo2 2 (2 * z - 1) := by
            dsimp only [Phi']; rw [if_pos ⟨z, hs7, rfl, hno43⟩]
          rw [hPhi'_eq, ht1n_def, if_pos hfv1]
          exact PhiNo2_le_phiNo2Nat 2 (2 * z - 1) (by omega)
        · have : S1 = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha h1 => h1in (h1 ▸ ha)
          rw [this, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hsc.le
      have hB : ∑ a ∈ S3, Phi' P' (2 ^ a * z - 1) ≤ (t3 : ℚ) / (SCALE : ℚ) := by
        by_cases h3in : 3 ∈ I_sm
        · have : S3 = {3} := by
            ext a; simp only [S3, Snot1, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ h3in, by omega⟩, h⟩⟩
          rw [this, Finset.sum_singleton, ht3_def]; simpa using hterm_le 3 h3in
        · have : S3 = ∅ := Finset.filter_eq_empty_iff.mpr fun a ha h3 => h3in (h3 ▸ (Finset.mem_filter.mp ha).1)
          rw [this, Finset.sum_empty]; exact div_nonneg (Nat.cast_nonneg _) hsc.le
      have hC : ∑ a ∈ SR, Phi' P' (2 ^ a * z - 1) ≤ (rs : ℚ) / (SCALE : ℚ) :=
        hrs_def ▸ hrest_bnd SR (fun a ha => by
          obtain ⟨ha1, ha3⟩ := Finset.mem_filter.mp ha
          obtain ⟨haI, hne1⟩ := Finset.mem_filter.mp ha1
          have hm := hIsm_sub haI
          rw [List.mem_toFinset] at hm; simp only [rootExps, List.mem_cons, List.not_mem_nil, or_false] at hm
          rw [List.mem_toFinset]; simp only [restL, List.mem_cons, List.not_mem_nil, or_false]; omega)
          (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
      linarith only [hsp1, hsp2, hA, hB, hC]
    have hmax : (v0 + t1n + t3 + rs + tl : ℕ) ≤ max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hmaxq : ((v0 + t1n + t3 + rs + tl : ℕ) : ℚ) / SCALE ≤
        ((max (v0 + t3 + rs + tl) (max (v0 + t1 + rs + tl) (v0 + t1n + t3 + rs + tl)) : ℕ) : ℚ) / SCALE :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmax) hsc.le
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div] at hmaxq
    linarith only [hrew, hsp, hv0', htail', hsm_le, hmaxq]

-- Helper 16: Abundance contradiction from U < 526478722 / SCALE!
private lemma abund_contradiction {n : ℕ} {F P' S : Finset ℕ} (hnpos : 0 < n)
    (hF : F = {3, 5, 7, 19, 31, 223, 991, 1783})
    (hFP'_disj : Disjoint F P')
    (hF_in : ∀ p ∈ F, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hP'_in : ∀ p ∈ P', p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS5777 : ∀ z ∈ S, 5777 ≤ z)
    (hP'_ge : ∀ p ∈ P', 7927 ≤ p)
    (hcover : n.primeFactors ⊆ insert 2 (F ∪ P' ∪ S))
    (ha48 : 48 ≤ padicValNat 2 n)
    (habund : 2 * n ≤ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p))
    (hU : (∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1)) + (∑ z ∈ S, (1 : ℚ) / ((z : ℚ) ^ 2 + 1)) <
      (526478722 : ℚ) / (SCALE : ℚ)) : False := by
  classical
  -- Step A: Divide habund by n = ∏ p ∈ n.primeFactors, p ^ n.factorization p!
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hnpos.ne'
  have h2_le : (2 : ℚ) ≤ ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) := by
    have hab_q : (2 : ℚ) * (n : ℚ) ≤ ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) := by
      exact_mod_cast habund
    have hnq : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      calc (n : ℚ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := congrArg Nat.cast hn_eq
        _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by push_cast; rfl
    have hnpos_q : (0 : ℚ) < n := by exact_mod_cast hnpos
    rw [← mul_le_mul_iff_left₀ hnpos_q]
    calc (2 : ℚ) * (n : ℚ) ≤ ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) := hab_q
      _ = (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) * (n : ℚ) := by
          rw [hnq, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro p hp
          have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 := by
            have := (Nat.prime_of_mem_primeFactors hp).ne_zero; positivity
          field_simp [hp0]; ring
  -- Step B: Split n.primeFactors = insert 2 (F ∪ P' ∪ S) (all pairwise disjoint!)
  have h2mem : 2 ∈ n.primeFactors := by
    have h2dvd : 2 ^ 48 ∣ n := by
      have hfac2 : padicValNat 2 n = n.factorization 2 := by
        rw [Nat.factorization_def n Nat.prime_two]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hnpos.ne').mpr (hfac2 ▸ ha48)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (dvd_pow_self 2 (by decide)).trans h2dvd, hnpos.ne'⟩
  have hS_in : ∀ z ∈ S, z ∈ n.primeFactors ∧ z ≠ 2 ∧ 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
    exact ⟨Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide)).trans hzsq, hnpos.ne'⟩,
      hz2, (hzp.pow_dvd_iff_le_factorization hnpos.ne').mp hzsq⟩
  have heq_pf : n.primeFactors = insert 2 (F ∪ P' ∪ S) := by
    apply Finset.Subset.antisymm hcover
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hrest
    · exact h2mem
    · rcases Finset.mem_union.mp hrest with hFP | hSm
      · rcases Finset.mem_union.mp hFP with hFm | hPm
        · exact (hF_in p hFm).1
        · exact (hP'_in p hPm).1
      · exact (hS_in p hSm).1
  have h2_not : 2 ∉ F ∪ P' ∪ S := by
    intro h
    rcases Finset.mem_union.mp h with hFP | hSm
    · rcases Finset.mem_union.mp hFP with hFm | hPm
      · exact (hF_in 2 hFm).2.1 rfl
      · exact (hP'_in 2 hPm).2.1 rfl
    · exact (hS_in 2 hSm).2.1 rfl
  have hFP_S_disj : Disjoint (F ∪ P') S := Finset.disjoint_left.mpr fun p hFP hSm => by
    have h2le := (hS_in p hSm).2.2
    rcases Finset.mem_union.mp hFP with hFm | hPm
    · have := (hF_in p hFm).2.2; omega
    · have := (hP'_in p hPm).2.2; omega
  rw [heq_pf, Finset.prod_insert h2_not, Finset.prod_union hFP_S_disj, Finset.prod_union hFP'_disj] at h2_le
  -- Bound each of the 4 products!
  have h2_fac : 1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2 ≤ 1 + (1 : ℚ) / (2 : ℚ) ^ 48 := by
    have hge48 : 48 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact ha48
    have hpow : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hge48
    have : (1 : ℚ) / (2 : ℚ) ^ n.factorization 2 ≤ (1 : ℚ) / (2 : ℚ) ^ 48 :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hF_fac : ∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 67108864 / 33572107 := by
    have hcongr : ∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = ∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ)) := by
      apply Finset.prod_congr rfl; intro p hp; rw [(hF_in p hp).2.2, pow_one]
    rw [hcongr, hF]; norm_num
  have hP'_eq : ∏ p ∈ P', (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      ∏ p ∈ P', (1 - (1 : ℚ) / ((p : ℚ) + 1))⁻¹ := by
    apply Finset.prod_congr rfl; intro p hp
    rw [(hP'_in p hp).2.2, pow_one]
    have hp7 : (7927 : ℚ) ≤ p := by exact_mod_cast hP'_ge p hp
    field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) + 1 ≠ 0 by linarith]; ring
  have hS_le : ∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z) ≤
      ∏ z ∈ S, (1 - (1 : ℚ) / ((z : ℚ) ^ 2 + 1))⁻¹ := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro z hz
    have h2le := (hS_in z hz).2.2
    have hz5 : (5777 : ℚ) ≤ z := by exact_mod_cast hS5777 z hz
    have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) h2le
    have h1 : 1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z ≤ 1 + (1 : ℚ) / (z : ℚ) ^ 2 := by
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (z : ℚ) ^ 2) hpow]
    have h2 : 1 + (1 : ℚ) / (z : ℚ) ^ 2 = (1 - (1 : ℚ) / ((z : ℚ) ^ 2 + 1))⁻¹ := by
      field_simp [show (z : ℚ) ^ 2 ≠ 0 by positivity, show (z : ℚ) ^ 2 + 1 ≠ 0 by positivity]; ring
    linarith
  set UP := ∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1)
  set US := ∑ z ∈ S, (1 : ℚ) / ((z : ℚ) ^ 2 + 1)
  have hUP_nn : 0 ≤ UP := Finset.sum_nonneg fun _ _ => by positivity
  have hUS_nn : 0 ≤ US := Finset.sum_nonneg fun _ _ => by positivity
  have hU_lt1 : UP + US < 1 := by
    have : (526478722 : ℚ) / (SCALE : ℚ) < 1 := by norm_num [SCALE]
    linarith
  have hP'_inv : ∏ p ∈ P', (1 - (1 : ℚ) / ((p : ℚ) + 1))⁻¹ ≤ (1 - UP)⁻¹ := by
    apply prod_one_sub_inv_le P' _ (fun _ _ => by positivity)
    · intro p hp; have hp7 : (7927 : ℚ) ≤ p := by exact_mod_cast hP'_ge p hp
      rw [div_lt_one (by linarith)]; linarith
    · linarith
  have hS_inv : ∏ z ∈ S, (1 - (1 : ℚ) / ((z : ℚ) ^ 2 + 1))⁻¹ ≤ (1 - US)⁻¹ := by
    apply prod_one_sub_inv_le S _ (fun _ _ => by positivity)
    · intro z hz; have hz5 : (5777 : ℚ) ≤ z := by exact_mod_cast hS5777 z hz
      rw [div_lt_one (by positivity)]; nlinarith
    · linarith
  have hprod_inv : (1 - UP)⁻¹ * (1 - US)⁻¹ ≤ (1 - (UP + US))⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀ (by linarith)
    nlinarith
  have hPS_le : (∏ p ∈ P', (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) *
      (∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z)) ≤ (1 - (UP + US))⁻¹ := by
    rw [hP'_eq]
    have h1 := mul_le_mul hP'_inv (hS_le.trans hS_inv) (Finset.prod_nonneg fun _ _ => by positivity)
      (inv_nonneg.mpr (by linarith))
    exact h1.trans hprod_inv
  have hbase_le : (1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2) *
      (∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) ≤
      (1 + (1 : ℚ) / (2 : ℚ) ^ 48) * (67108864 / 33572107) := by
    rw [hF_fac]; exact mul_le_mul_of_nonneg_right h2_fac (by norm_num)
  have hcomb : (2 : ℚ) ≤ ((1 + (1 : ℚ) / (2 : ℚ) ^ 48) * (67108864 / 33572107)) * (1 - (UP + US))⁻¹ := by
    have hnn1 : 0 ≤ (∏ p ∈ P', (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) *
        (∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    have h1 := mul_le_mul hbase_le hPS_le hnn1 (by positivity)
    have hassoc : (1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2) *
      (((∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) *
        (∏ p ∈ P', (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p))) *
        (∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z))) =
      ((1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ F, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p))) *
      ((∏ p ∈ P', (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) *
        (∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ n.factorization z))) := by ring
    linarith
  have hpos : (0 : ℚ) < 1 - (UP + US) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  have hnum : (1 + (1 : ℚ) / (2 : ℚ) ^ 48) * (67108864 / 33572107) < 2 * (1 - (526478722 : ℚ) / (SCALE : ℚ)) := by
    norm_num [SCALE]
  linarith

-- Helper 17: Linear duality bound ∑_{z ∈ S} U_z z < 192314599 / SCALE for k ≥ 8!
private lemma S_sum_lt_rem {n : ℕ} {P' S : Finset ℕ}
    (hk_ge : 8 ≤ S.card)
    (hnot8 : S.card = 8 → ∀ s ∈ S, s ∈ ({6841, 10321, 15391, 17839, 22531, 30781, 35311} : Finset ℕ) →
      n.factorization (2 * s - 1) = 1 → n.factorization (4 * s - 3) = 1 → n.factorization (8 * s - 1) ≠ 1)
    (hS_ge_lin : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z)
    (hS_prime : ∀ z ∈ S, z.Prime)
    (hsum_inv_S : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / ((S.card : ℚ) + 3))
    (hP'_props : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true ∧ n.factorization p = 1)
    (Rz : ℕ → Finset ℕ)
    (hRz : ∀ z ∈ S, ∀ r ∈ Rz z, r ∈ P' ∧ ordCompl[2] (r + 1) = z) :
    ∑ z ∈ S, ((1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ Rz z, Phi' P' r) < (192314599 : ℚ) / (SCALE : ℚ) := by
  classical
  have hS_ge5777 : ∀ z ∈ S, 5777 ≤ z := fun z hz => by have := hS_ge_lin z hz; omega
  have hP'_3 : ∀ p ∈ P', p.Prime ∧ 7927 ≤ p ∧ fermatValid p = true :=
    fun p hp => ⟨(hP'_props p hp).1, (hP'_props p hp).2.1, (hP'_props p hp).2.2.1⟩
  let U_z (z : ℕ) : ℚ := (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ Rz z, Phi' P' r
  have hU_z_mod105_if : ∀ z ∈ S, U_z z ≤ (if z % 3 = 1 then (1254 / 1000 : ℚ) else (75 / 100 : ℚ)) / (z : ℚ) := fun z hz =>
    bucket_z_mod105_bound (hS_prime z hz) (hS_ge5777 z hz) hP'_3 (Rz z) (hRz z hz)
  have hU_z_mod105 : ∀ z ∈ S, U_z z ≤ (1254 / 1000 : ℚ) / (z : ℚ) := fun z hz => by
    have h := hU_z_mod105_if z hz
    have hzq : (5777 : ℚ) ≤ z := by exact_mod_cast hS_ge5777 z hz
    by_cases hz1 : z % 3 = 1
    · rwa [if_pos hz1] at h
    · rw [if_neg hz1] at h; exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
  have hsumS11 : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 11 := by
    have hk11 : (11 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (by omega : 11 ≤ S.card + 3)
    exact hsum_inv_S.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk11)
  have hsc : (0 : ℚ) < SCALE := by norm_num [SCALE]
  change ∑ z ∈ S, U_z z < (192314599 : ℚ) / (SCALE : ℚ)
  by_cases hk10 : 10 ≤ S.card
  · -- Case 1: k ≥ 10 -> pure mod-105 bound!
    have hk13 : (13 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (by omega : 13 ≤ S.card + 3)
    have h1 : ∑ z ∈ S, U_z z ≤ (1254 / 1000 : ℚ) * ∑ z ∈ S, (1 : ℚ) / (z : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz => by
        have := hU_z_mod105 z hz; linarith [show (1254 / 1000 : ℚ) * (1 / (z : ℚ)) = (1254 / 1000 : ℚ) / (z : ℚ) by ring]
    have h2 : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 13 :=
      hsum_inv_S.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk13)
    have h3 : (1254 / 1000 : ℚ) * ((4 / 2097 : ℚ) / 13) < (192314599 : ℚ) / (SCALE : ℚ) := by norm_num [SCALE]
    nlinarith
  by_cases hk9 : S.card = 9
  · -- Case 2: k = 9 -> split 6841 ∈ S vs 6841 ∉ S!
    have hsumS12 : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 12 := by
      have h12 : ((S.card : ℚ) + 3) = 12 := by rw [hk9]; norm_num
      rwa [h12] at hsum_inv_S
    by_cases h6841 : 6841 ∈ S
    · -- Subcase 2a: 6841 ∈ S!
      have h6841_u : U_z 6841 ≤ (175971000 : ℚ) / (SCALE : ℚ) := by
        have hb := (bucket_z_uNat_bound prime_6841 (by decide) (by decide)
          hP'_3
          (Rz 6841) (hRz 6841 h6841)).1
        have hle : (uNat 6841 : ℚ) ≤ 175971000 := nat_cast_le_ofNat ok_fixed_vals.2.2.2.2.2
        exact hb.trans (div_le_div_of_nonneg_right hle hsc.le)
      rw [← Finset.add_sum_erase _ _ h6841]
      have hrest_inv : ∑ z ∈ S.erase 6841, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 12 - 1 / 6841 := by
        have h1 := Finset.add_sum_erase S (fun z => (1 : ℚ) / (z : ℚ)) h6841
        have h2 : (1 : ℚ) / ((6841 : ℕ) : ℚ) = (1 : ℚ) / 6841 := by norm_num
        linarith only [hsumS12, h1, h2]
      have hrest_u : ∑ z ∈ S.erase 6841, U_z z ≤ (1254 / 1000 : ℚ) * ((4 / 2097 : ℚ) / 12 - 1 / 6841) := by
        calc ∑ z ∈ S.erase 6841, U_z z
            ≤ ∑ z ∈ S.erase 6841, (1254 / 1000 : ℚ) * (1 / (z : ℚ)) :=
              Finset.sum_le_sum fun z hz => by
                have := hU_z_mod105 z (Finset.mem_of_mem_erase hz)
                linarith [show (1254 / 1000 : ℚ) * (1 / (z : ℚ)) = (1254 / 1000 : ℚ) / (z : ℚ) by ring]
          _ = (1254 / 1000 : ℚ) * ∑ z ∈ S.erase 6841, (1 : ℚ) / (z : ℚ) := (Finset.mul_sum ..).symm
          _ ≤ (1254 / 1000 : ℚ) * ((4 / 2097 : ℚ) / 12 - 1 / 6841) :=
              mul_le_mul_of_nonneg_left hrest_inv (by norm_num)
      have hnum : (175971000 : ℚ) / (SCALE : ℚ) + (1254 / 1000 : ℚ) * ((4 / 2097 : ℚ) / 12 - 1 / 6841) <
          (192314599 : ℚ) / (SCALE : ℚ) := by norm_num [SCALE]
      linarith
    · -- Subcase 2b: 6841 ∉ S! Linear duality: U_z z ≤ (115/100)/z + 104/120000000 for ALL z ∈ S!
      have hlin9 : ∀ z ∈ S, U_z z ≤ (115 / 100 : ℚ) / (z : ℚ) + (104 / 120000000 : ℚ) := by
        intro z hz
        have hzge6302 : 6302 ≤ z := by have := hS_ge_lin z hz; rw [hk9] at this; omega
        have hzne6841 : z ≠ 6841 := fun h => h6841 (h ▸ hz)
        have hzq : (6302 : ℚ) ≤ z := by exact_mod_cast hzge6302
        by_cases hlt : z < 120000
        · by_cases hz1 : z % 3 = 1
          · have hz2 : z % 2 ≠ 0 := prime_ge_1899_no_small_dvd (hS_prime z hz) (by omega) (by decide) (by decide)
            have hchk := (check_all_lt_120000 (by omega) (by omega) hlt).2
            have hcand := isCandZ_of_prime (hS_prime z hz) (by omega) hz1
            simp only [checkZ9, hcand, hzge6302, decide_true, Bool.true_and, Bool.and_true, bne_iff_ne, ne_eq,
              hzne6841, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
            have hnat : 15000000 * uNat z * z ≤ (17250000 + 13 * z) * SCALE := hchk
            have hu := (bucket_z_uNat_bound (hS_prime z hz) (by omega) hz1
              hP'_3
              (Rz z) (hRz z hz)).1
            have hnat_q : (15000000 : ℚ) * (uNat z : ℚ) * (z : ℚ) ≤ (17250000 + 13 * (z : ℚ)) * (SCALE : ℚ) := by
              exact_mod_cast hnat
            have hle : (uNat z : ℚ) / (SCALE : ℚ) ≤ (115 / 100 : ℚ) / (z : ℚ) + (104 / 120000000 : ℚ) := by
              rw [div_le_iff₀ hsc]
              have hzpos : (0 : ℚ) < z := by linarith
              rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < 15000000 * (z : ℚ))]
              have hrew : ((115 / 100 : ℚ) / (z : ℚ) + (104 / 120000000 : ℚ)) * (SCALE : ℚ) * (15000000 * (z : ℚ)) =
                  (17250000 + 13 * (z : ℚ)) * (SCALE : ℚ) := by field_simp [hzpos.ne']; ring
              linarith
            exact hu.trans hle
          · -- z % 3 = 2 => U_z z ≤ (75/100)/z ≤ (115/100)/z + 104/120000000!
            have h1 := hU_z_mod105_if z hz
            rw [if_neg hz1] at h1
            have h2 : (75 / 100 : ℚ) / (z : ℚ) ≤ (115 / 100 : ℚ) / (z : ℚ) :=
              div_le_div_of_nonneg_right (by norm_num) (by linarith)
            linarith
        · -- z ≥ 120000 => (1254/1000)/z ≤ (115/100)/z + 104/120000000!
          have hzq120 : (120000 : ℚ) ≤ z := by exact_mod_cast (by omega : 120000 ≤ z)
          have h1 := hU_z_mod105 z hz
          have h2 : (1254 / 1000 : ℚ) / (z : ℚ) ≤ (115 / 100 : ℚ) / (z : ℚ) + (104 / 120000000 : ℚ) := by
            have : (104 / 1000 : ℚ) / (z : ℚ) ≤ (104 / 1000 : ℚ) / 120000 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzq120
            linarith [show (1254 / 1000 : ℚ) / (z : ℚ) = (115 / 100 : ℚ) / (z : ℚ) + (104 / 1000 : ℚ) / (z : ℚ) by ring,
                      show (104 / 1000 : ℚ) / 120000 = (104 / 120000000 : ℚ) by norm_num]
          exact h1.trans h2
      have hsum9 : ∑ z ∈ S, U_z z ≤ (115 / 100 : ℚ) * (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + 9 * (104 / 120000000 : ℚ) := by
        calc ∑ z ∈ S, U_z z
            ≤ ∑ z ∈ S, ((115 / 100 : ℚ) / (z : ℚ) + (104 / 120000000 : ℚ)) := Finset.sum_le_sum hlin9
          _ = (115 / 100 : ℚ) * (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + (S.card : ℚ) * (104 / 120000000 : ℚ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1; apply Finset.sum_congr rfl; intro z _; ring
          _ = (115 / 100 : ℚ) * (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + 9 * (104 / 120000000 : ℚ) := by rw [hk9]; norm_num
      have hnum : (115 / 100 : ℚ) * ((4 / 2097 : ℚ) / 12) + 9 * (104 / 120000000 : ℚ) < (192314599 : ℚ) / (SCALE : ℚ) := by
        norm_num [SCALE]
      nlinarith
  · -- Case 3: k = 8 -> hnot8 gives no s ∈ S ∩ special7 with 2s-1, 4s-3, 8s-1 all simple!
    have hk8_eq : S.card = 8 := by omega
    have hno_sp := hnot8 hk8_eq
    -- Linear duality: U_z z ≤ 1/z + 254/120000000 for ALL z ∈ S!
    have hlin8 : ∀ z ∈ S, U_z z ≤ (1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ) := by
      intro z hz
      have hz5777 := hS_ge5777 z hz
      have hzq : (5777 : ℚ) ≤ z := by exact_mod_cast hz5777
      by_cases hlt : z < 120000
      · by_cases hz1 : z % 3 = 1
        · have hz2 : z % 2 ≠ 0 := prime_ge_1899_no_small_dvd (hS_prime z hz) (by omega) (by decide) (by decide)
          have hchk := (check_all_lt_120000 (by omega) hz5777 hlt).1
          have hcand := isCandZ_of_prime (hS_prime z hz) hz5777 hz1
          simp only [checkZ8, hcand, ↓reduceIte, decide_eq_true_eq] at hchk
          have hpair := bucket_z_uNat_bound (hS_prime z hz) hz5777 hz1
            hP'_3
            (Rz z) (hRz z hz)
          by_cases hsp7 : isSpecial7 z = true
          · rw [if_pos hsp7] at hchk
            have hnot3 : ¬ (2 * z - 1 ∈ P' ∧ 4 * z - 3 ∈ P' ∧ 8 * z - 1 ∈ P') := by
              rintro ⟨h1, h2, h3⟩
              have hz_fin : z ∈ ({6841, 10321, 15391, 17839, 22531, 30781, 35311} : Finset ℕ) := by
                simp only [isSpecial7, Bool.or_eq_true, beq_iff_eq] at hsp7
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases hsp7 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega
              exact hno_sp z hz hz_fin (hP'_props _ h1).2.2.2 (hP'_props _ h2).2.2.2 (hP'_props _ h3).2.2.2
            have hu := hpair.2 ⟨hsp7, hnot3⟩
            have hnat_q : (60000000 : ℚ) * (uNatSkip z : ℚ) * (z : ℚ) ≤ (60000000 + 127 * (z : ℚ)) * (SCALE : ℚ) := by
              exact_mod_cast hchk
            have hle : (uNatSkip z : ℚ) / (SCALE : ℚ) ≤ (1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ) := by
              rw [div_le_iff₀ hsc]
              have hzpos : (0 : ℚ) < z := by linarith
              rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < 60000000 * (z : ℚ))]
              have hrew : ((1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ)) * (SCALE : ℚ) * (60000000 * (z : ℚ)) =
                  (60000000 + 127 * (z : ℚ)) * (SCALE : ℚ) := by field_simp [hzpos.ne']; ring
              linarith
            exact hu.trans hle
          · rw [if_neg hsp7] at hchk
            have hu := hpair.1
            have hnat_q : (60000000 : ℚ) * (uNat z : ℚ) * (z : ℚ) ≤ (60000000 + 127 * (z : ℚ)) * (SCALE : ℚ) := by
              exact_mod_cast hchk
            have hle : (uNat z : ℚ) / (SCALE : ℚ) ≤ (1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ) := by
              rw [div_le_iff₀ hsc]
              have hzpos : (0 : ℚ) < z := by linarith
              rw [← mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < 60000000 * (z : ℚ))]
              have hrew : ((1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ)) * (SCALE : ℚ) * (60000000 * (z : ℚ)) =
                  (60000000 + 127 * (z : ℚ)) * (SCALE : ℚ) := by field_simp [hzpos.ne']; ring
              linarith
            exact hu.trans hle
        · -- z % 3 = 2 => U_z z ≤ (75/100)/z ≤ 1/z + 254/120000000!
          have h1 := hU_z_mod105_if z hz
          rw [if_neg hz1] at h1
          have h2 : (75 / 100 : ℚ) / (z : ℚ) ≤ (1 : ℚ) / (z : ℚ) :=
            div_le_div_of_nonneg_right (by norm_num) (by linarith)
          linarith
      · -- z ≥ 120000 => (1254/1000)/z ≤ 1/z + 254/120000000!
        have hzq120 : (120000 : ℚ) ≤ z := by exact_mod_cast (by omega : 120000 ≤ z)
        have h1 := hU_z_mod105 z hz
        have h2 : (1254 / 1000 : ℚ) / (z : ℚ) ≤ (1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ) := by
          have : (254 / 1000 : ℚ) / (z : ℚ) ≤ (254 / 1000 : ℚ) / 120000 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzq120
          linarith [show (1254 / 1000 : ℚ) / (z : ℚ) = (1 : ℚ) / (z : ℚ) + (254 / 1000 : ℚ) / (z : ℚ) by ring,
                    show (254 / 1000 : ℚ) / 120000 = (254 / 120000000 : ℚ) by norm_num]
        exact h1.trans h2
    have hsum8 : ∑ z ∈ S, U_z z ≤ (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + 8 * (254 / 120000000 : ℚ) := by
      calc ∑ z ∈ S, U_z z
          ≤ ∑ z ∈ S, ((1 : ℚ) / (z : ℚ) + (254 / 120000000 : ℚ)) := Finset.sum_le_sum hlin8
        _ = (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + (S.card : ℚ) * (254 / 120000000 : ℚ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ z ∈ S, (1 : ℚ) / (z : ℚ)) + 8 * (254 / 120000000 : ℚ) := by rw [hk8_eq]; norm_num
    have hnum : (4 / 2097 : ℚ) / 11 + 8 * (254 / 120000000 : ℚ) < (192314599 : ℚ) / (SCALE : ℚ) := by
      norm_num [SCALE]
    linarith

-- Helper 18: Linear lower bound on z ∈ S and budget on ∑ 1/z
private lemma S_budget_bounds {S : Finset ℕ}
    (hsep : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) ∧
    (∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / ((S.card : ℚ) + 3)) := by
  classical
  constructor
  · intro z hz
    have hzk : S.card + 3 ≤ z := (hsep z hz).2
    have hfac_ge1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
      intro w hw
      have hwkq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hsep w hw).2
      rw [le_div_iff₀ (by linarith)]; linarith
    have hsingle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
      have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤
          ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) := by
        rw [← Finset.mul_prod_erase _ _ hz]
        have h1 := one_le_prod_rat (S.erase z) (fun w => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))
          (fun w hw => hfac_ge1 w (Finset.mem_of_mem_erase hw))
        nlinarith [hfac_ge1 z hz]
      exact hle.trans hupper
    have hzkq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hzk
    rw [div_le_div_iff₀ (by linarith) (by norm_num)] at hsingle
    have hq : (2101 : ℚ) * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
    exact_mod_cast hq
  · have h1 : 1 + ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ 2101 / 2097 := by
      rw [Finset.mul_sum]
      calc 1 + ∑ z ∈ S, ((S.card : ℚ) + 3) * (1 / (z : ℚ))
          ≤ ∏ z ∈ S, (1 + ((S.card : ℚ) + 3) * (1 / (z : ℚ))) :=
            one_add_sum_le_prod_one_add S _ fun z hz => by positivity
        _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
            apply Finset.prod_le_prod (fun _ _ => by positivity)
            intro z hz
            have hzkq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hsep z hz).2
            have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
            rw [le_div_iff₀ hden]
            have : (1 + ((S.card : ℚ) + 3) * (1 / (z : ℚ))) * ((z : ℚ) - 2 - (S.card : ℚ)) =
                (z : ℚ) + 1 - ((S.card : ℚ) + 3) * ((S.card : ℚ) + 2) / (z : ℚ) := by
              field_simp [show (z : ℚ) ≠ 0 by linarith]; ring
            rw [this]
            have : (0 : ℚ) ≤ ((S.card : ℚ) + 3) * ((S.card : ℚ) + 2) / (z : ℚ) := by positivity
            linarith
        _ ≤ 2101 / 2097 := hupper
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < (S.card : ℚ) + 3)]; linarith

-- Main theorem!
theorem main_ineq : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1.H1 := by
  classical
  intro n hnpos S hS hSne hsep hupper h3 h5 h7 h19 h31 h223 h991 h1783 hsmall ha48 hsdiv habund
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hk8, hnot8⟩ := hcontra
  have hk_ge : 8 ≤ S.card := hk8
  obtain ⟨hS_ge_lin, hsum_inv_S⟩ := S_budget_bounds hsep hupper
  have hS_ge5777 : ∀ z ∈ S, 5777 ≤ z := fun z hz => by have := hS_ge_lin z hz; clear h3 h5 h7 h19 h31 h223 h991 h1783; omega
  have hS_prime : ∀ z ∈ S, z.Prime := fun z hz => ((hS z).mp hz).1
  -- Step 2: Fixed primes F and simple primes P'
  let F : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783}
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hF_sub_P : F ⊆ P := by
    intro q hq
    have hq_info : q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q < 5777 := by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, h3, by decide, by decide⟩
      · exact ⟨by norm_num, h5, by decide, by decide⟩
      · exact ⟨by norm_num, h7, by decide, by decide⟩
      · exact ⟨prime_19, h19, by decide, by decide⟩
      · exact ⟨prime_31, h31, by decide, by decide⟩
      · exact ⟨prime_223, h223, by decide, by decide⟩
      · exact ⟨prime_991, h991, by decide, by decide⟩
      · exact ⟨prime_1783, h1783, by decide, by decide⟩
    clear h3 h5 h7 h19 h31 h223 h991 h1783
    have hnotS : q ∉ S := fun h => by have := hS_ge5777 q h; omega
    have hpos : 1 ≤ n.factorization q := hq_info.1.factorization_pos_of_dvd hnpos.ne' hq_info.2.1
    have hlt2 : n.factorization q < 2 := by
      by_contra hge2
      exact hnotS ((hS q).mpr ⟨hq_info.1, hq_info.2.2.1,
        (hq_info.1.pow_dvd_iff_le_factorization hnpos.ne').mpr (by omega)⟩)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_info.1, hq_info.2.1, hnpos.ne'⟩,
      hq_info.2.2.1, by omega⟩
  clear h3 h5 h7 h19 h31 h223 h991 h1783
  let P' := P \ F
  have hP_eq : P = F ∪ P' := (Finset.union_sdiff_of_subset hF_sub_P).symm
  have hFP'_disj : Disjoint F P' := Finset.disjoint_sdiff
  have hP'_basic : ∀ p ∈ P', p.Prime ∧ 1899 ≤ p ∧ p ∉ S ∧ n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpf, hp2, hpe1⟩ := Finset.mem_filter.mp hpP
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hdv := Nat.dvd_of_mem_primeFactors hpf
    have hge : 1899 ≤ p := by
      by_contra hlt
      have hsm := hsmall p hpr hdv (by omega)
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hpF
      rcases hsm with rfl | h | h | h | h | h | h | h | h
      · exact hp2 rfl
      all_goals exact hpF (by omega)
    have hnotS : p ∉ S := fun hs => by
      have h2 := (hpr.pow_dvd_iff_le_factorization hnpos.ne').mp ((hS p).mp hs).2.2; omega
    exact ⟨hpr, hge, hnotS, hpe1⟩
  have hP'_mul_dvd : (∏ p ∈ F, (p + 1)) * (∏ p ∈ P', (p + 1)) ∣ 2 * n := by
    rw [← Finset.prod_union hFP'_disj, ← hP_eq]; exact hsdiv
  have hP'_dvd : (∏ p ∈ P', (p + 1)) ∣ 2 * n := (dvd_mul_left _ _).trans hP'_mul_dvd
  have hP'_no_bad : ∀ p ∈ P', ¬ 3 ∣ p + 1 ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 31 ∣ p + 1 ∧ ¬ 223 ∣ p + 1 := by
    intro p hp
    have hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∈ F → q ∣ (∏ r ∈ F, (r + 1)) → ¬ q ∣ p + 1 := by
      intro q hqp hq2 hqF hqprod hqdvd
      have hq1 : n.factorization q = 1 := (Finset.mem_filter.mp (hF_sub_P hqF)).2.2
      have hq2n := fac_two_mul_eq_one hnpos.ne' hqp hq2 hq1
      have hsq : q ^ 2 ∣ 2 * n := by
        rw [sq]; exact (mul_dvd_mul hqprod (hqdvd.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hp))).trans hP'_mul_dvd
      exact not_sq_dvd_of_fac_eq_one (mul_ne_zero (by decide) hnpos.ne') hqp hq2n hsq
    refine ⟨hbad 3 (by norm_num) (by decide) (by simp [F]) (dvd_trans (⟨2, rfl⟩ : 3 ∣ 5 + 1) (Finset.dvd_prod_of_mem (fun r => r + 1) (by simp [F]))),
            hbad 5 (by norm_num) (by decide) (by simp [F]) (dvd_trans (⟨4, rfl⟩ : 5 ∣ 19 + 1) (Finset.dvd_prod_of_mem (fun r => r + 1) (by simp [F]))),
            hbad 7 (by norm_num) (by decide) (by simp [F]) (dvd_trans (⟨32, rfl⟩ : 7 ∣ 223 + 1) (Finset.dvd_prod_of_mem (fun r => r + 1) (by simp [F]))),
            hbad 31 prime_31 (by decide) (by simp [F]) (dvd_trans (⟨32, rfl⟩ : 31 ∣ 991 + 1) (Finset.dvd_prod_of_mem (fun r => r + 1) (by simp [F]))),
            hbad 223 prime_223 (by decide) (by simp [F]) (dvd_trans (⟨8, rfl⟩ : 223 ∣ 1783 + 1) (Finset.dvd_prod_of_mem (fun r => r + 1) (by simp [F])))⟩
  have hP'_fv : ∀ p ∈ P', fermatValid p = true := fun p hp => by
    have hb := hP'_basic p hp; have hnb := hP'_no_bad p hp
    exact fermatValid_of_prime hb.1 hb.2.1 hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2.1 hnb.2.2.2.2
  have hfac_sub : ∀ p ∈ P', ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 →
      q = 19 ∨ q = 991 ∨ q = 1783 ∨ q ∈ P' ∨ q ∈ S := by
    intro p hp q hqp hq2 hqd
    have hq2n : q ∣ 2 * n := (hqd.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hp)).trans hP'_dvd
    have hqn : q ∣ n := (hqp.dvd_mul.mp hq2n).resolve_left fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd)
    have hnb := hP'_no_bad p hp
    by_cases hqS : q ∈ S
    · exact Or.inr (Or.inr (Or.inr (Or.inr hqS)))
    · have hqe1 : n.factorization q = 1 := by
        have hpos := hqp.factorization_pos_of_dvd hnpos.ne' hqn
        have hlt2 : n.factorization q < 2 := by
          by_contra h2; exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hnpos.ne').mpr (by omega)⟩)
        omega
      have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqn, hnpos.ne'⟩, hq2, hqe1⟩
      by_cases hqF : q ∈ F
      · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hqF
        rcases hqF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hqd hnb.1
        · exact absurd hqd hnb.2.1
        · exact absurd hqd hnb.2.2.1
        · exact Or.inl rfl
        · exact absurd hqd hnb.2.2.2.1
        · exact absurd hqd hnb.2.2.2.2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hqP, hqF⟩))))
  have hP'_7927 : ∀ p ∈ P', 7927 ≤ p :=
    P'_ge_7927 (fun p hp => ⟨(hP'_basic p hp).1, (hP'_basic p hp).2.1, hP'_fv p hp⟩)
      (fun z hz => ⟨hS_prime z hz, hS_ge5777 z hz⟩)
      (fun p hp h19sq => not_sq_dvd_of_fac_eq_one (mul_ne_zero (by decide) hnpos.ne') prime_19
        (fac_two_mul_eq_one hnpos.ne' prime_19 (by decide) (Finset.mem_filter.mp (hF_sub_P (by simp [F]))).2.2)
        (h19sq.trans ((Finset.dvd_prod_of_mem (fun r => r + 1) hp).trans hP'_dvd)))
      hfac_sub
  -- Step 3: Telescope ∑_{p ∈ P'} 1/(p+1) ≤ ∑_{r ∈ R_P} Phi' P' r!
  have htele := telescope_P' hnpos.ne'
    (fun p hp => ⟨(hP'_basic p hp).1, hP'_7927 p hp, hP'_fv p hp,
      fac_two_mul_eq_one hnpos.ne' (hP'_basic p hp).1 (by have := hP'_7927 p hp; omega) (hP'_basic p hp).2.2.2⟩)
    hP'_dvd (fun z hz => ⟨hS_prime z hz, hS_ge5777 z hz⟩) hfac_sub
  -- Partition R_P into R_fixed ∪ R_deg2 ∪ ⋃_{z ∈ S} R_z!
  let R_P := P'.filter fun p => 19 ∣ p + 1 ∨ 991 ∣ p + 1 ∨ 1783 ∣ p + 1 ∨ ∀ q ∈ P', ¬ q ∣ p + 1
  let R_fixed := P'.filter fun p => 19 ∣ p + 1 ∨ 991 ∣ p + 1 ∨ 1783 ∣ p + 1 ∨ ordCompl[2] (p + 1) = 1
  let R_rem := R_P \ R_fixed
  let R_deg1 := R_rem.filter fun r => ordCompl[2] (r + 1) ∈ S
  let R_deg2 := R_rem.filter fun r => ordCompl[2] (r + 1) ∉ S
  have hR_rem_prop : ∀ r ∈ R_rem, r ∈ P' ∧ (ordCompl[2] (r + 1)).primeFactors ⊆ S ∧ ordCompl[2] (r + 1) ≠ 1 := by
    intro r hr
    obtain ⟨hrR, hrnf⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hrP', hcond⟩ := Finset.mem_filter.mp hrR
    simp only [R_fixed, Finset.mem_filter, not_and, not_or] at hrnf
    obtain ⟨h19n, h991n, h1783n, hm1n⟩ := hrnf hrP'
    have hnoP' : ∀ q ∈ P', ¬ q ∣ r + 1 := by
      rcases hcond with h | h | h | h
      · exact absurd h h19n
      · exact absurd h h991n
      · exact absurd h h1783n
      · exact h
    refine ⟨hrP', fun q hq => ?_, hm1n⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h ▸ hqd)
    have hqr : q ∣ r + 1 := hqd.trans (Nat.ordCompl_dvd (r + 1) 2)
    rcases hfac_sub r hrP' q hqp hq2 hqr with rfl | rfl | rfl | hP | hSm
    · exact absurd hqr h19n
    · exact absurd hqr h991n
    · exact absurd hqr h1783n
    · exact absurd hqr (hnoP' q hP)
    · exact hSm
  have hRP_le : ∑ r ∈ R_P, Phi' P' r ≤
      (∑ r ∈ R_fixed, Phi' P' r) + (∑ r ∈ R_deg2, Phi' P' r) + ∑ r ∈ R_deg1, Phi' P' r := by
    have hsub : R_P ⊆ R_fixed ∪ R_rem := fun r hr => by
      by_cases hf : r ∈ R_fixed
      · exact Finset.mem_union_left _ hf
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, hf⟩)
    have hdisj : Disjoint R_fixed R_rem := Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have h1 : ∑ r ∈ R_P, Phi' P' r ≤ ∑ r ∈ R_fixed ∪ R_rem, Phi' P' r :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => by
        rcases Finset.mem_union.mp hr with hf | hrm
        · have := hP'_7927 r (Finset.mem_filter.mp hf).1; exact Phi'_nonneg P' r (by omega)
        · have := hP'_7927 r (hR_rem_prop r hrm).1; exact Phi'_nonneg P' r (by omega)
    rw [Finset.sum_union hdisj] at h1
    have h2 := (Finset.sum_filter_add_sum_filter_not R_rem (fun r => ordCompl[2] (r + 1) ∈ S) (Phi' P')).symm
    linarith
  -- Bound R_fixed and R_deg2!
  have hB_fixed := bucket_fixed_bound hnpos.ne'
    (fun p hp => ⟨(hP'_basic p hp).1, hP'_7927 p hp, hP'_fv p hp⟩) hP'_dvd
    (fac_two_mul_eq_one hnpos.ne' prime_19 (by decide) (Finset.mem_filter.mp (hF_sub_P (by simp [F]))).2.2)
    (fac_two_mul_eq_one hnpos.ne' prime_991 (by decide) (Finset.mem_filter.mp (hF_sub_P (by simp [F]))).2.2)
    (fac_two_mul_eq_one hnpos.ne' prime_1783 (by decide) (Finset.mem_filter.mp (hF_sub_P (by simp [F]))).2.2)
    (fun z hz => ⟨hS_prime z hz, hS_ge5777 z hz⟩) hfac_sub
  have hsumS11 : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ≤ (4 / 2097 : ℚ) / 11 := by
    have hk11 : (11 : ℚ) ≤ (S.card : ℚ) + 3 := by
      have : 11 ≤ S.card + 3 := by omega
      exact_mod_cast this
    exact hsum_inv_S.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk11)
  have hB_deg2 := bucket_deg2_bound (fun p hp => ⟨(hP'_basic p hp).1, hP'_7927 p hp⟩)
    (fun z hz => ⟨hS_prime z hz, hS_ge5777 z hz⟩) hsumS11 R_deg2
    (fun r hr => by
      obtain ⟨hrm, hnotS⟩ := Finset.mem_filter.mp hr
      have hp := hR_rem_prop r hrm
      exact ⟨hp.1, hp.2.1, hp.2.2, hnotS⟩)
  -- Group R_deg1 by z = ordCompl[2] (r + 1) ∈ S!
  let Rz (z : ℕ) := R_deg1.filter fun r => ordCompl[2] (r + 1) = z
  have hdeg1_sum : ∑ r ∈ R_deg1, Phi' P' r = ∑ z ∈ S, ∑ r ∈ Rz z, Phi' P' r :=
    (Finset.sum_fiberwise_of_maps_to (g := fun r => ordCompl[2] (r + 1))
      (fun r hr => (Finset.mem_filter.mp hr).2) (Phi' P')).symm
  let U_z (z : ℕ) : ℚ := (1 : ℚ) / ((z : ℚ) ^ 2 + 1) + ∑ r ∈ Rz z, Phi' P' r
  have hS_total_lt : ∑ z ∈ S, U_z z < (192314599 : ℚ) / (SCALE : ℚ) :=
    S_sum_lt_rem hk_ge hnot8 hS_ge_lin hS_prime hsum_inv_S
      (fun p hp => ⟨(hP'_basic p hp).1, hP'_7927 p hp, hP'_fv p hp, (hP'_basic p hp).2.2.2⟩)
      Rz (fun z _ r hr => ⟨(hR_rem_prop r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1, (Finset.mem_filter.mp hr).2⟩)
  -- Step 4: Combine everything and contradict habund!
  have hU_tot : (∑ p ∈ P', (1 : ℚ) / ((p : ℚ) + 1)) + (∑ z ∈ S, (1 : ℚ) / ((z : ℚ) ^ 2 + 1)) <
      (526478722 : ℚ) / (SCALE : ℚ) := by
    have hsum_Uz : ∑ z ∈ S, U_z z = (∑ z ∈ S, (1 : ℚ) / ((z : ℚ) ^ 2 + 1)) + ∑ r ∈ R_deg1, Phi' P' r := by
      dsimp only [U_z]; rw [Finset.sum_add_distrib, hdeg1_sum]
    have hnum : (334064123 : ℚ) / (SCALE : ℚ) + (100000 : ℚ) / (SCALE : ℚ) + (192314599 : ℚ) / (SCALE : ℚ) =
        (526478722 : ℚ) / (SCALE : ℚ) := by ring
    linarith
  have hcover : n.primeFactors ⊆ insert 2 (F ∪ P' ∪ S) := by
    intro p hp
    by_cases hp2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl hp2)
    · apply Finset.mem_insert_of_mem
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdv := Nat.dvd_of_mem_primeFactors hp
      have hpos := hpr.factorization_pos_of_dvd hnpos.ne' hdv
      by_cases h1 : n.factorization p = 1
      · apply Finset.mem_union_left
        rw [← hP_eq]; exact Finset.mem_filter.mpr ⟨hp, hp2, h1⟩
      · apply Finset.mem_union_right
        exact (hS p).mpr ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hnpos.ne').mpr (by omega)⟩
  exact abund_contradiction hnpos rfl hFP'_disj
    (fun p hp => by have h := Finset.mem_filter.mp (hF_sub_P hp); exact ⟨h.1, h.2.1, h.2.2⟩)
    (fun p hp => by have h := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1; exact ⟨h.1, h.2.1, h.2.2⟩)
    hS hS_ge5777 hP'_7927 hcover ha48 habund hU_tot

end FalkH1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1.H1 :=
  FalkH1.main_ineq

