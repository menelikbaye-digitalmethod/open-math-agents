import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H1_R1

/-!
Let A and B be the smallest and largest denominators. A reciprocal sum of 1
implies 2A ≤ B+1. If 2p < B < 3p for a prime p > 3, then p is excluded and
2p would be the sole multiple of p. If a neighbor of 2p is prime, it is
excluded too. These consecutive omissions contradict the gap bound.

Two overlapping windows cover the possible maxima through the stated
exponent cutoff, using primality certificates checked by the kernel.
The remaining exponents are split by the maximum denominator. The residual
hypotheses use natural arithmetic after clearing denominators.
The lemma excluding p uses the argument in the parent reduction (#60971).
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H1_R1

open Finset

private theorem prime_cannot_be_unique {T : Finset ℕ} {p x : ℕ}
    (hp : p.Prime) (hx : x ∈ T) (hpx : p ∣ x)
    (positive : ∀ d ∈ T, 0 < d)
    (others : ∀ d ∈ T, d ≠ x → ¬ p ∣ d)
    (hsum : ∑ d ∈ T, 1 / (d : ℝ) = 1) : False := by
  let B := T.erase x
  let L := ∏ d ∈ B, d
  have hsplit : 1 / (x : ℝ) + ∑ d ∈ B, 1 / (d : ℝ) = 1 :=
    (add_sum_erase T (fun d : ℕ => 1 / (d : ℝ)) hx).trans hsum
  have hclear : L + x * (∑ d ∈ B, L / d) = x * L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have h := congrArg (fun z : ℝ => (x : ℝ) * L * z) hsplit
    rw [mul_add, mul_one, mul_assoc, mul_comm (L : ℝ), ← mul_assoc,
      mul_one_div, div_self (by exact_mod_cast (positive x hx).ne'), one_mul] at h
    rw [← h, add_right_inj, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_prod_of_mem id hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (positive d (mem_of_mem_erase hd)).ne')]
    ring
  have hL : x ∣ L := (Nat.dvd_add_left (dvd_mul_right x _)).mp
    (hclear ▸ dvd_mul_right x L)
  obtain ⟨d, hd, hpd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp (hpx.trans hL)
  exact others d (mem_of_mem_erase hd) (ne_of_mem_erase hd) hpd


private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

private theorem prime_obstruction (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (S : Finset ℕ) (hm : p ∈ S) (hb : ∀ d ∈ S, 0 < d ∧ d < 3*p) :
    ∑ d ∈ S, 1/(d:ℝ) ≠ 1 := by
  intro hsum
  let B := (S.erase p).erase (2*p)
  let L := B.lcm id
  let k : ℕ := if 2*p ∈ S then 3 else 2
  have hsub : ∀ d ∈ B, d ∈ S := fun d hd => mem_of_mem_erase (mem_of_mem_erase hd)
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp B (by
    intro d hd hpd
    obtain ⟨i, rfl⟩ := hpd
    have hbounds := hb (p*i) (hsub _ hd)
    have hi1 : 0 < i := by
      by_contra! h
      have : i = 0 := by omega
      simp [this] at hbounds
    have hi3 : i < 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left p h
      omega
    have hc : i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl
    · have hn := (mem_erase.mp (mem_of_mem_erase hd)).1
      simp at hn
    · have hn := (mem_erase.mp hd).1
      exact hn (Nat.mul_comm _ _))
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsplit : (k:ℝ)/(2*(p:ℝ)) + (∑ d ∈ B, 1/(d:ℝ)) = 1 := by
    have hfirst := add_sum_erase S (fun d : ℕ => 1/(d:ℝ)) hm
    rw [hsum] at hfirst
    by_cases hmem : 2*p ∈ S
    · have hne : 2*p ≠ p := by omega
      have hsecond := add_sum_erase (S.erase p) (fun d : ℕ => 1/(d:ℝ))
        (mem_erase.mpr ⟨hne,hmem⟩)
      rw [← hsecond] at hfirst
      simp only [k, if_pos hmem, Nat.cast_ofNat]
      have heq : (3:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) + 1/((2*p:ℕ):ℝ) := by
        push_cast
        field_simp
        <;> ring
      rw [heq, add_assoc]
      exact hfirst
    · have he : B = S.erase p := erase_eq_of_notMem (fun h => hmem (mem_of_mem_erase h))
      have heq : (2:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) := by field_simp
      simp only [k, if_neg hmem, Nat.cast_ofNat]
      rw [heq, he]
      exact hfirst
  have clear : k*L + (2*p)*(∑ d ∈ B, L/d) = (2*p)*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have he := congrArg (fun z : ℝ => (2*(p:ℝ))*(L:ℝ)*z) hsplit
    rw [mul_add, mul_one, show (2*(p:ℝ))*(L:ℝ)*((k:ℝ)/(2*(p:ℝ))) =
      (k:ℝ)*(L:ℝ) by field_simp] at he
    rw [← he, add_right_inj]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hb d (hsub d hd)).1.ne')]
    ring
  have hdv : p ∣ k*L + (2*p)*(∑ d ∈ B, L/d) := clear ▸ dvd_mul_of_dvd_left (dvd_mul_left p 2) L
  have hterm : p ∣ (2*p)*(∑ d ∈ B, L/d) := dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  have hd := (Nat.dvd_add_left hterm).mp hdv
  rcases hp.dvd_mul.mp hd with hk | hl
  · have hk0 : 0 < k := by dsimp [k]; split <;> omega
    have hk3 : k ≤ 3 := by dsimp [k]; split <;> omega
    have := Nat.le_of_dvd hk0 hk
    omega
  · exact hL hl


private theorem minimum_bound (R : Finset ℕ) {A B : ℕ}
    (hA : ∀ d ∈ R, A ≤ d) (hB : ∀ d ∈ R, d ≤ B) (hpos : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : 2*A ≤ B+1 := by
  have hR : (A:ℝ) ≤ R.card := calc
    (A:ℝ) = (A:ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by rw [hs, mul_one]
    _ ≤ ∑ _ ∈ R, (1:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hpos d hd
      rw [mul_one_div, div_le_one hd0]
      exact_mod_cast hA d hd
    _ = R.card := by simp
  have ha : A ≤ R.card := by exact_mod_cast hR
  have hc : R.card ≤ (Icc A B).card := card_le_card
    (fun d hd => mem_Icc.mpr ⟨hA d hd,hB d hd⟩)
  rw [Nat.card_Icc] at hc
  omega

private theorem pair_obstruction (R : Finset ℕ) {A B p : ℕ}
    (hAR : A ∈ R) (hBR : B ∈ R) (hmax : ∀ d ∈ R, d ≤ B)
    (hpos : ∀ d ∈ R, 0 < d) (hAB : 2*A ≤ B+1)
    (hbig : 3 < p) (h2pB : 2*p < B) (hBp3 : B < 3*p)
    (hp : p.Prime) (hr : (2*p-1).Prime ∨ (2*p+1).Prime)
    (hdense : ∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : False := by
  have prime_missing (r : ℕ) (hrp : r.Prime) (hr3 : 3 < r)
      (hrB : B < 3*r) : r ∉ R := by
    intro hrR
    exact prime_obstruction r hrp hr3 R hrR
      (fun d hd => ⟨hpos d hd,(hmax d hd).trans_lt hrB⟩) hs
  have hpR : p ∉ R := prime_missing p hp hbig hBp3
  have h2pR : 2*p ∉ R := by
    intro h
    apply prime_cannot_be_unique hp h (dvd_mul_left _ _) hpos ?_ hs
    intro d hd hne hdiv
    obtain ⟨k,rfl⟩ := hdiv
    have hgt := hpos _ hd
    have hle := hmax _ hd
    have hk : k < 3 := by
      by_contra! hk
      have : 3*p ≤ p*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hk
      omega
    interval_cases k
    · simp at hgt
    · exact hpR (by simpa using hd)
    · exact hne (by omega)
  rcases hr with hr | hr
  · have hnot := prime_missing (2*p-1) hr (by omega) (by omega)
    rcases hdense A hAR B hBR (2*p-1) (by omega) (by omega) with h | h
    · exact hnot h
    · rw [show 2*p-1+1=2*p by omega] at h
      exact h2pR h
  · have hnot := prime_missing (2*p+1) hr (by omega) (by omega)
    exact (hdense A hAR B hBR (2*p) (by omega) h2pB).elim h2pR hnot

private theorem natural_sum_eq (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) :
    let L := R.lcm id
    (∑ d ∈ R, L/d) = L := by
  let L := R.lcm id
  have hsum : (∑ d ∈ R, ((L/d : ℕ) : ℝ)) = (L:ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := Finset.dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d hd).ne')]
    ring
  rw [hs,mul_one] at hsum
  exact_mod_cast hsum

private theorem iterated_squaring_mod (p a s : ℕ) :
    Nat.rec (a % p) (fun _ x => x ^ 2 % p) s = a ^ (2 ^ s) % p := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.rec (a % p) (fun _ x => x ^ 2 % p) s) ^ 2 % p = a ^ (2 ^ (s+1)) % p
    rw [ih, pow_succ 2, pow_mul, ← Nat.pow_mod]

private theorem prime_from_squares {n k s a : ℕ} (hk : 0 < k) (hlarge : k < (1 <<< (s+1)))
    (hn : n = k * (1 <<< (s+1)) + 1)
    (hres : Nat.rec (a % n) (fun _ x => x ^ 2 % n) s = n - 1) : n.Prime := by
  simp only [Nat.shiftLeft_eq, one_mul] at hlarge hn
  let Q : ℕ := 2 ^ (s+1)
  have hQ : 0 < Q := Nat.two_pow_pos _
  have hQ2 : 2 ≤ Q := by dsimp [Q]; rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hn3 : 3 ≤ n := by
    have hmul := Nat.mul_le_mul_right Q (show 1 ≤ k by omega)
    change n = k*Q+1 at hn
    simp only [one_mul] at hmul
    omega
  have n_odd : ¬ 2 ∣ n := by
    have two_dvd : 2 ∣ k * Q := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    change n = k*Q+1 at hn
    omega
  have hmod : a ^ (2 ^ s) ≡ n-1 [MOD n] := by
    unfold Nat.ModEq
    rw [← iterated_squaring_mod n a s, hres, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  by_contra hcomp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := fun h => n_odd (h ▸ hrn)
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnz : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
  have hrpow : (a : ZMod r) ^ (2 ^ s) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hrn)
    simpa [Nat.cast_sub (show 1 ≤ n by omega), hnz] using he
  have hnot : (-1 : ZMod r) ≠ 1 := by
    intro h
    have he : (2 : ZMod r) = 0 := by linear_combination -h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast he)))
  have ha : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.two_pow_pos s).ne'] at hrpow
    exact neg_ne_zero.mpr one_ne_zero hrpow.symm
  have hfull : (a : ZMod r) ^ (2 ^ (s+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hrpow]
    norm_num
  have hord : orderOf (a : ZMod r) = Q :=
    orderOf_eq_prime_pow (by simpa [hrpow] using hnot) hfull
  have hdiv : Q ∣ r - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  have hqr : Q < r := by
    have := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hdiv
    omega
  have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  change k < Q at hlarge
  change n = k * Q + 1 at hn
  nlinarith [Nat.mul_lt_mul_of_pos_right hlarge hQ, Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)]

private def primeNeighbor (p : ℕ) : Prop :=
  3 < p ∧ p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime)

private theorem cover_windows {q low high : ℕ}
    (hl : primeNeighbor low) (hh : primeNeighbor high) (hlo : 2*low ≤ 2*q)
    (hoverlap : 2*high < 3*low) (hhi : 4*q ≤ 3*high) (B : ℕ)
    (hB : 2*q+1 ≤ B) (hB' : B < 4*q) :
    ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  by_cases h : B ≤ 2*high
  · exact ⟨low, hl, by omega, by omega⟩
  · exact ⟨high, hh, by omega, by omega⟩

private abbrev Certificate := ℕ × ℕ × ℕ × ℕ

private def candidate (c : Certificate) : ℕ := c.1 * (1 <<< (c.2.1+1)) + 1

private def verifyPair (c : Certificate) : Bool :=
  let ⟨k,s,a,b⟩ := c
  let scale := 1 <<< (s+1)
  let p := candidate c
  let r := 2*p-1
  decide (0 < k ∧ k < scale ∧ 3 < p) &&
    (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
    (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)

private theorem verifyPair_sound (c : Certificate) (h : verifyPair c = true) :
    primeNeighbor (candidate c) := by
  rcases c with ⟨k,s,a,b⟩
  let scale := 1 <<< (s+1)
  let p := k*scale+1
  let r := 2*p-1
  change (decide (0 < k ∧ k < scale ∧ 3 < p) &&
    (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
    (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hscale,hbig⟩,ha⟩,hb⟩ := h
  change primeNeighbor p
  refine ⟨hbig, prime_from_squares hk hscale rfl ha, Or.inl ?_⟩
  have hscale2 : 1 <<< ((s+1)+1) = 2 * scale := by
    simp [scale, Nat.shiftLeft_eq, pow_succ, mul_comm]
  apply prime_from_squares (s := s+1) (k := k) hk
  · rw [hscale2]
    omega
  · rw [hscale2]
    dsimp only [p]
    rw [Nat.mul_add]
    have : 2 * (k*scale) = k * (2*scale) := by ring
    omega
  · exact hb

private def verifyRow (index : ℕ) (row : Certificate × Certificate) : Bool :=
  let q := 1 <<< (2*index)
  let low := candidate row.1
  let high := candidate row.2
  decide (2*low ≤ 2*q ∧ 2*high < 3*low ∧ 4*q ≤ 3*high) &&
    verifyPair row.1 && verifyPair row.2

private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate × Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hi : first ≤ i) (hi' : i < first + rows.length) (B : ℕ)
    (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) :
    ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  have hn : i-first < rows.length := by omega
  let row := rows[i-first]
  have hm : (row, first + (i-first)) ∈ rows.zipIdx first := by
    rw [List.mk_add_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hn
  rw [Nat.add_sub_of_le hi] at hm
  have h := List.all_eq_true.mp verified _ hm
  change verifyRow i row = true at h
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,ho,hh⟩,hpl⟩,hph⟩ := h
  exact cover_windows (verifyPair_sound _ hpl) (verifyPair_sound _ hph) hl ho hh B hB hB'

set_option maxRecDepth 4096 in
private theorem window_8 (B : ℕ) (hB : 2*(1 <<< (2*4))+1 ≤ B) (hB' : B < 4*(1 <<< (2*4))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 251 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 359 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_10 (B : ℕ) (hB : 2*(1 <<< (2*5))+1 ≤ B) (hB' : B < 4*(1 <<< (2*5))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 937 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 1399 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_12 (B : ℕ) (hB : 2*(1 <<< (2*6))+1 ≤ B) (hB' : B < 4*(1 <<< (2*6))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 3697 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 5479 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_14 (B : ℕ) (hB : 2*(1 <<< (2*7))+1 ≤ B) (hB' : B < 4*(1 <<< (2*7))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 14621 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 21859 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_16 (B : ℕ) (hB : 2*(1 <<< (2*8))+1 ≤ B) (hB' : B < 4*(1 <<< (2*8))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 58417 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 87383 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_18 (B : ℕ) (hB : 2*(1 <<< (2*9))+1 ≤ B) (hB' : B < 4*(1 <<< (2*9))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 233021 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 349529 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_20 (B : ℕ) (hB : 2*(1 <<< (2*10))+1 ≤ B) (hB' : B < 4*(1 <<< (2*10))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 958501 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 1437697 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_22 (B : ℕ) (hB : 2*(1 <<< (2*11))+1 ≤ B) (hB' : B < 4*(1 <<< (2*11))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 3728821 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 5592869 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_12_19 (i : ℕ) (hi : 12 ≤ i) (hi' : i ≤ 19)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1005, 13,
      10299302,
      17114064),
     (375, 15,
      16835282,
      25331181)),
    ((975, 15,
      62819222,
      85158050),
     (1401, 15,
      56499279,
      133993706)),
    ((2019, 16,
      151376373,
      102872898),
     (45, 22,
      48510621,
      739831874)),
    ((4095, 17,
      543545472,
      1961488829),
     (1533, 19,
      46664241,
      558633070)),
    ((7905, 18,
      168719260,
      7682858714),
     (5481, 19,
      4267580946,
      5644156971)),
    ((7875, 20,
      14026845547,
      17912986746),
     (357, 25,
      16556787184,
      28076706141)),
    ((3693, 23,
      46064090848,
      19329269563),
     (2769, 24,
      90721762913,
      52410799978)),
    ((14868, 23,
      119464563807,
      123668720445),
     (21933, 23,
      249017785222,
      551286230907))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 12 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_20_27 (i : ℕ) (hi : 20 ≤ i) (hi' : i ≤ 27)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((14805, 25,
      970334063214,
      1519952183455),
     (22032, 25,
      1454635527957,
      273915307261)),
    ((14883, 27,
      3141872679292,
      7453331986022),
     (21966, 27,
      125336216012,
      7056299304006)),
    ((15090, 29,
      4299930565912,
      19043178061407),
     (22002, 29,
      6334284180539,
      15297267911314)),
    ((15330, 31,
      34488924392540,
      117986912006626),
     (22050, 31,
      86205074408507,
      86531738193646)),
    ((15807, 33,
      118812154121857,
      187606469916314),
     (21897, 33,
      95609782108851,
      220744320916348)),
    ((16161, 35,
      230051385096906,
      181520162113987),
     (22566, 35,
      992049651344465,
      435053128483589)),
    ((15690, 37,
      1894304784148861,
      5289602422396491),
     (22239, 37,
      1975345843531355,
      6494904736646948)),
    ((15246, 39,
      16245817538612224,
      30244017117168215),
     (22668, 39,
      24119459148200143,
      19476165251961824))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 20 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_28_35 (i : ℕ) (hi : 28 ≤ i) (hi' : i ≤ 35)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((259149, 37,
      48629637233865788,
      128766566300045075),
     (24249, 41,
      81208621209413613,
      79097104965133459)),
    ((15123, 43,
      102457634717110287,
      252946560613243721),
     (22641, 43,
      218257524147819425,
      626543113711277327)),
    ((15435, 45,
      823834546146373071,
      718900255255424947),
     (22947, 45,
      659877904531303137,
      1695121829012727791)),
    ((15045, 47,
      3332727796661486125,
      898251971959870819),
     (22311, 47,
      3006587001018733868,
      10028932019096196782)),
    ((16194, 49,
      16829147093330784223,
      15655079181621353816),
     (23664, 49,
      9704214607649185354,
      18499889531703756723)),
    ((15561, 51,
      56794651231400259411,
      72190696524158472902),
     (22941, 51,
      48612640892714460806,
      26393314980073808622)),
    ((237195, 49,
      20727808418561758291,
      330061632460250394123),
     (22197, 53,
      115013556389367834903,
      46639521593892341498)),
    ((15660, 55,
      926948781057036443148,
      1370544938175023800002),
     (23115, 55,
      319184141655652312712,
      9530304960667824453))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 28 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_36_43 (i : ℕ) (hi : 36 ≤ i) (hi' : i ≤ 43)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((15630, 57,
      1507622738267504643883,
      6175546250063556746442),
     (23199, 57,
      1698557953092585615447,
      10670577418047834586479)),
    ((259500, 55,
      9955973974109620744345,
      4384934560512075445382),
     (24273, 59,
      23073572084029796753818,
      25224702456927947633516)),
    ((16242, 61,
      45364329015289854958480,
      97976768250676402709337),
     (24174, 61,
      1550791373917919557342,
      221705011738956387559176)),
    ((16125, 63,
      154668626503754144646447,
      113629131104599426123630),
     (22548, 63,
      143397673565660820182691,
      71651101801733778014398)),
    ((238284, 61,
      216085011030015639919105,
      1067910717556872145412313),
     (22239, 65,
      713628343600115029663601,
      2117234860702840960799548)),
    ((15456, 67,
      3205206445902819149760797,
      786353985066877695654600),
     (22275, 67,
      869784142942863209768318,
      1484762875044957546351679)),
    ((15285, 69,
      17068470872179656601324687,
      5576132879305782665084449),
     (22425, 69,
      26012944290264745446339563,
      46050891229813443505772100)),
    ((15471, 71,
      12423848236287012450591139,
      62018292872191306117935876),
     (22365, 71,
      27389782235696555436758332,
      198105590961331103471903491))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 36 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_44_51 (i : ℕ) (hi : 44 ≤ i) (hi' : i ≤ 51)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((236025, 69,
      66479249130540723029699709,
      144750110859907580645817078),
     (349677, 69,
      396884092430451358058646618,
      505600846931525993339252206)),
    ((14958, 75,
      898349576313019126248705647,
      1144015109805386671734566668),
     (352170, 71,
      541296073769462642027155887,
      2941297109896518258535167873)),
    ((234207, 73,
      815682444025385522964772950,
      869955660580941633050963183),
     (350520, 73,
      4173173253066770084361112561,
      13059081436440000254707864625)),
    ((236733, 75,
      12271500313957821397802619182,
      30256163965229776938206416151),
     (22143, 79,
      14150251512140657117011850295,
      20411255441293938843395598217)),
    ((15099, 81,
      40905376856023336724775512782,
      8064327799618183939286550325),
     (22497, 81,
      29713653044728492507152280083,
      161483884995466032716004161902)),
    ((14691, 83,
      216108011603359903613588831732,
      153814961441787994349688160925),
     (349938, 79,
      68428504742586003091821227021,
      5985928961286223435094568789)),
    ((15885, 85,
      219342177713091816079544711526,
      1128246248219343965656599459797),
     (23055, 85,
      1032843465910940763199041404977,
      204550556321013665578329096480)),
    ((236835, 83,
      4423955319042679143001200809250,
      3640549813754515679590594284167),
     (22170, 87,
      5471112668432053728650342917562,
      3167949953546431094389362319014))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 44 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_52_59 (i : ℕ) (hi : 52 ≤ i) (hi' : i ≤ 59)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((238284, 85,
      14751206672990165600879779220227,
      5387370175278892514121051635092),
     (22254, 89,
      4703431238543860359158609414154,
      17116806466823142379382942214353)),
    ((16776939, 81,
      6482166109562956215645592727722,
      33804391905216352842804025243392),
     (24573, 91,
      51991755597349699358085464942105,
      176345002499249818283389344746975)),
    ((16002, 93,
      155109108492337397098509669929042,
      294905545312909279999672824960765),
     (23907, 93,
      38796008575209849369499186939050,
      552161476053412904935687376599184)),
    ((15555, 95,
      790749097218147905411995218230459,
      2267523540236264382626920457640853),
     (23286, 95,
      1329819536619044373141944683893103,
      2721540782636691907454529125663777)),
    ((244647, 93,
      4375928069842250990258418627779213,
      6656927928066950579598563638915548),
     (359787, 93,
      6992637257931631189214143668843589,
      13213016027677041105984289610627700)),
    ((259935, 95,
      7984757672010474160603373509364450,
      30482632987697718123895425807987873),
     (24240, 99,
      8382292230031376139124044543042779,
      38135167016775054264093486390250931)),
    ((234399, 97,
      19210902295389049575438177805401817,
      58365265367569026905131519677821029),
     (21924, 101,
      32335452849872646317654181213384812,
      50190870147832842667701198177943358)),
    ((15453, 103,
      300646661340233017151788969059378981,
      17452171641963037961132743155529510),
     (349848, 99,
      221510441630409476826110443207623504,
      77473744314731314441329026533452157))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 52 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_60_67 (i : ℕ) (hi : 60 ≤ i) (hi' : i ≤ 67)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((242760, 101,
      589614192103133202966087806241796190,
      933806781724106992117073827185540751),
     (22632, 105,
      1316331986080136479497028974287424238,
      1535110061675462195959573799350312348)),
    ((240411, 103,
      3427477404638565871380148374137647679,
      2767696379252514571333041186268626511),
     (350436, 103,
      6775491495011644836891751141661152693,
      982636407543435104183176868048384367)),
    ((15402, 109,
      19106457958959779322196607198232194512,
      34077004618401543822416683248143198627),
     (352767, 105,
      1935895094583899234864333297815528569,
      43767651470645871217810134123851833070)),
    ((240420, 107,
      49814375643225805148303826536177658640,
      4052056839426266088264952867687242584),
     (357981, 107,
      41408581064553047087355467474464404707,
      176377175578257556866734591774778261847)),
    ((15135, 113,
      259311591464639959065766736883912381072,
      526718609818606271419413744245006060499),
     (22437, 113,
      319477301030055940487412028570840490479,
      426062623442817979330782575990334087038)),
    ((250245, 111,
      625115292820049808052751583331462276720,
      837588164445214227003154457034650554352),
     (23058, 115,
      1307999020119385387571938741004704473348,
      40390975287433866482256863837394952970)),
    ((15969, 117,
      1754376580206073451381546222727358945859,
      5838389140934497948534506445401846094636),
     (23022, 117,
      463778700412301289277007794056967804460,
      2773223209884802815051035950796153309573)),
    ((16335, 119,
      11986817684522761006934133961632698496122,
      29766507805625995617069323704179032718369),
     (349863, 115,
      2831351829295732703735294777120637364584,
      2566955557100207431209542901785256127625))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 60 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_68_75 (i : ℕ) (hi : 68 ≤ i) (hi' : i ≤ 75)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((236259, 117,
      38134534935257478495715495432700127424262,
      28537348880535985037329653928385118706324),
     (22029, 121,
      80483927836584830984718729535695678218214,
      99653040242881811215317086148724871485150)),
    ((259380, 119,
      138339033474511231902796846427093179460690,
      583400542869241295558324340305156838363440),
     (24315, 123,
      481239057594284593200914005364950577931736,
      743687440244677501562603584785136939397976)),
    ((15657, 125,
      1189877631912904513681609756575566233067570,
      591666716450561325373235433186146852148881),
     (22449, 125,
      269783333901741190357493174289834507950850,
      3325372589974542732848031615865000844753457)),
    ((258840, 123,
      4799358881608172648229217046888685699187216,
      3510592398931265274797828604616844150478499),
     (24243, 127,
      4199999573609119324307139960436701664489381,
      7165758950546377094014018715982064481071472)),
    ((247017, 125,
      13928624909522074729599208593707976270500194,
      35380067876044944663376961230740225487725478),
     (22635, 129,
      27425600535872837964903392987595438342627558,
      51222739464626768820836918205792374784260801)),
    ((15153, 131,
      20523626408744537333438417947827667863527884,
      149252500236013832899879675496764889343237789),
     (22566, 131,
      18954687441604787643427512157096141261889226,
      105328685559525362203512719832269734688373682)),
    ((234567, 129,
      214472218394989808767226145201017895208462395,
      495740886938693713899042722677930275645375196),
     (351294, 129,
      5229586341444194690458913652181983638204642,
      916899414434529041127438569828312583850045373)),
    ((15135, 135,
      323376493085835410876617154537788775375038852,
      1552808841715221004493384374217792169315002905),
     (353850, 131,
      1858681486607890541183827384133840333398947300,
      336257475616419222394353492871720790680302969))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 68 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_76_83 (i : ℕ) (hi : 76 ≤ i) (hi' : i ≤ 83)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((238365, 133,
      2596418884125454817302904262480007157396945897,
      9907621952148828462032849286340473132586157171),
     (352194, 133,
      2272718014289997412213547161265191411589003879,
      5669594253754778438015356001768998884825248396)),
    ((233958, 135,
      506454011875976644833858298384772892512024222,
      840134544025986125202162111236932956088113440),
     (349815, 135,
      6027831965506337318614617723887971414152056060,
      21431627124043129338684206134676094859964295803)),
    ((238515, 137,
      80493916304566653659593410512678847456476894766,
      97091612527822524855793831082367916080294968303),
     (349689, 137,
      4304599438387794734114779582186961127863165787,
      125591684101463680420182128741336660436661102389)),
    ((241131, 139,
      305718748062608323212037077069162837533383886291,
      628071811762581792316815852963163696005693876227),
     (352818, 139,
      43507226713354134902618198919415224005606091798,
      928906987261358457699178200236898134903501159971)),
    ((16359, 145,
      257041761696219637992557144145942972502669916526,
      2468203102581113478215673396158419873283632058039),
     (22305, 145,
      1303140174269537440204503363882804380013912086748,
      391303959341641872952711200198028061642981817477)),
    ((241140, 143,
      4705524436039451378237518325645824920979481692850,
      6595382266131245463414259363537418281061832725798),
     (350943, 143,
      767384523083183200867989661498203207154218346883,
      1169260007874089180040406635822205390930224167173)),
    ((244527, 145,
      21208326294674262421316507408963115693106592515869,
      43111451452931405020194894043148013918993249346199),
     (22275, 149,
      8013772622363568864974273795027921141040332480387,
      62522079575073936442599194425710428806237118019735)),
    ((241368, 147,
      52279133390657490060278180612463359058523731163652,
      66783138264628341137952377949099333737774870940897),
     (358491, 147,
      9671822409130420855486423343776096009887336252911,
      51072740483755590556497073800535966753331317320247))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 76 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_84_91 (i : ℕ) (hi : 84 ≤ i) (hi' : i ≤ 91)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((233094, 149,
      76551468165918448411667633627863888986188599265537,
      254536233563221410075312123798785318416047558837820),
     (349605, 149,
      17343058541797299954026712517216202120421157894461,
      532312490801198654696033448372929579203242885004541)),
    ((241665, 151,
      730306431027469319873920789271544860596106426030446,
      564944575442982826036620099515555827872161540343223),
     (355041, 151,
      1743606288608261747493176296589347910091743320120098,
      340577760225969697535221916771067114863328136191193)),
    ((241065, 153,
      2142625405217297587533730069261971514028131844180689,
      7648944714744925134828765214999689981458073222684334),
     (22299, 157,
      2750115719153909261674442672973437441541178649506789,
      704990820149126986769718331066330782942626237345357)),
    ((244476, 155,
      20384972073465651228675827192904558071170404949436811,
      20801940147584394342538738348327893316250046977303003),
     (364596, 155,
      10012926468072856966466411918122645024668037765335733,
      33559920932986895657424347930941870040946325049100612)),
    ((250764, 157,
      47943842696261908433572054919067197310231518828248455,
      88939534937826196458135708134717833017540232092000305),
     (23142, 161,
      585745038497623873223628829934282810186417182719741,
      228681052759165681416724947930007601450256811958544120)),
    ((15288, 163,
      76680115982865366940159532347910135792591542133257852,
      506601614147473941843243064805897863685817578054449867),
     (353766, 159,
      267377766783205270837826754884307239923594483029858815,
      804185694668732013100467288778176746057678861342633972)),
    ((15660, 165,
      1077988080071531933331035970680415444594157000482154472,
      712490135802425895229860841005511905061383217362179251),
     (352377, 161,
      708276939637211414896884672577184580868970788165535956,
      223796636500112201183457787497995565421587460602229509)),
    ((237693, 163,
      2055542635598568016808737391876019377397233053059212553,
      4466530150669946397596262298360273876038587329179883968),
     (351123, 163,
      1437637750081905814920885290353238091531039820189774204,
      14728026571605007559884113996911610575118261220305745182))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 84 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_92_99 (i : ℕ) (hi : 92 ≤ i) (hi' : i ≤ 99)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((992790, 163,
      19270276813097008845177315210562989467321901504468533476,
      26558457408790756940148233277172560373036418882318343745),
     (23262, 169,
      26016988637102337502692909869890634484903680978836291123,
      8067499860021528130121746043227442734945403664147871359)),
    ((243423, 167,
      13601925914393093537881679315256821602513244084971101947,
      24307250949379189123717505321473588621957595922287823721),
     (362310, 167,
      93684637847027601159824140047966148759249379522791670245,
      83152062580538642994309244762739103664562551658594358142)),
    ((258099, 169,
      324808690299139254678268600615074977778381214076720120298,
      231606569496644111238273054682945078827597411677200481328),
     (384084, 169,
      564906451333460679545498315134756488055909069611538568477,
      895507196442092298343961854296751307428895340364385986238)),
    ((247605, 171,
      741640467982538406501989269160769186009757775053193238177,
      1186090130890267825654542757296806971809504323564842910875),
     (357540, 171,
      1227663064519932384557306857853104788458164806596797810610,
      3224273083089970206767030568011400144179665929308235354671)),
    ((237255, 173,
      4925176597967358702018936302466929770891967165224334804736,
      3318292721756196289082251675642809231442183636433657244752),
     (351324, 173,
      3793589707591605297483678118889510481371320246146768494435,
      9033798078822823535187898444370705280924409615654688486153)),
    ((15426, 179,
      267582012160451668827985045742190511932403326204638280773,
      7280086666698828412414299142828981699885320559551858606707),
     (355176, 175,
      32115744122247820443361136820872225727771736666086254008536,
      49312972125034904063561713380004561430945422773895972556077)),
    ((15087, 181,
      57557249511795755734248423289490778734186094432806037755671,
      100511824903038420157160527105844286426773197773683462683372),
     (354414, 177,
      97514668785094339563516570291237275138982994919962511217108,
      43907279115414681609141227756195902403035692029155529688001)),
    ((239031, 179,
      214212549485535608745078599771033171253275731676888800077294,
      696202824622449511646843561731774009493238979563106087710269),
     (352815, 179,
      363730407399134908281707697744238509106161358487872303035573,
      243634606623506545946922784325836266793374346925959122528459))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 92 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_100_107 (i : ℕ) (hi : 100 ≤ i) (hi' : i ≤ 107)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((241089, 181,
      532976075385879818211853785766821797424058444922384264772428,
      2361259695230693552490764013567906065483879391225658402706546),
     (354855, 181,
      2142362627837595554379808197030995891776006599826149659358527,
      616097662307916098082156067846950337019141056147624929116623)),
    ((1007379, 181,
      1556348752752411508866904267786248316154201470199408219339361,
      10891002419117051293841148611340892967823603550581978855914660),
     (372381, 183,
      6224459313359039763826430411627878811268463693706508226889003,
      10905716986794049761927187338219392323360233567436938919627368)),
    ((246345, 185,
      12445093793199394653109350680169625700669131956147835448365308,
      6378102741229605287974035017870173705631616124668675079491168),
     (356127, 185,
      30014238629900898063472545544269463866671780818664327650713626,
      36666890233990557723053129399454827413252235461166123279633172)),
    ((1007979, 185,
      31799996793690391898133155705658161600127795798301558225790408,
      146906798928540143752123708049164245082003847130288696979238715),
     (23436, 191,
      50587883628009542958790767878181576601815378654694469441774679,
      142204403992079670320733275348970882387919249630846314286083450)),
    ((244104, 189,
      264383001420899479636439327611293569187960746143624882297352002,
      723686681834286301321660212891272268010197424073244464021192743),
     (363825, 189,
      218959352724170974115969250831863308601542888018658656838757466,
      180234759454040839625879102782004270763782862576559843058619383)),
    ((237738, 191,
      655248141036742163742056612596147641953396653006574141793814722,
      2116327542701633806538251309025114313166542756120460950485118346),
     (350025, 191,
      457886030938670123419599532386176023949200429317237012386339590,
      3268185595296202313827139510522959964611569007141388140907527134)),
    ((239199, 193,
      464944137534919127501638275774692675946334248676846047294032690,
      3586539822939528722638795239279968480837787013185676082115287340),
     (357960, 193,
      4891433821697577654655193808190012120493963157354266662617275502,
      13991840974777133282044089598940837833621908694285425258662213651)),
    ((260280, 195,
      4675784597750188014500343411338087595227197582853690997227501361,
      38949852685025829975775664571558226774492916208210372210210074254),
     (23445, 199,
      22406925088332217699361703434247453429220898277386510104519257022,
      13024266270588812184885389840541900899910244361557073581730680486))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 100 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_108_115 (i : ℕ) (hi : 108 ≤ i) (hi' : i ≤ 115)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((973125, 195,
      5915368224290098803298426105932016855197551749861128120380848416,
      129165589246238220372190698467943567288424460287281471779781055300),
     (364389, 197,
      59155260330047464666590468419791670069685604505482734795346517998,
      193728361310876563546009897042945060254504998122137217265909653674)),
    ((966987, 197,
      323502153553735221330733507475470492455499133892914097315557890331,
      343499954776573673311314913195786822426510969951651540866010900657),
     (362586, 199,
      95019436324956993968736171597537366013399566472616872923904419424,
      1005729436101982206324438059243720903305091511790757398105922658888)),
    ((243684, 201,
      901955603408680768047636941520848625511898970259221026247023278630,
      1785983664611928281501630199794579425742682438946741970639450965953),
     (22005, 205,
      257536266363894890538137776563873040605871334425811069036497286576,
      3743760957362079242977517330040596031557442258802451056666536808922)),
    ((241761, 203,
      4060384065200781785153953373279214136216083993741043762347684293003,
      93516195122934553559999436282450349300154075391566772881915160779),
     (353301, 203,
      1587812819729826681410971165705257034243724403541326842398130012831,
      3925455141158506735693727970705038472915025646780625928736312094020)),
    ((260949, 205,
      16793986845664487307776738535235367402328599489150127408088646468601,
      5863062178841340536848800934313799395168419733524482973927729396456),
     (353685, 205,
      462564787101452533646284466176190513332794918611599543786930150358,
      50895618587392258363293736926305000054453715230867504409719516709301)),
    ((239388, 207,
      58776711109408145998853377846659085029522029431721835539470203945164,
      57515686254000354695244631631346270408985182328048590468683166388647),
     (350520, 207,
      74789589826948853537000698297394614680579459231549467482594331273156,
      43417085268451689033864334423265232664886735457811463864328382008919)),
    ((247650, 209,
      8200687195409591376542756026423502581410852079195695686851602889810,
      670696430653884953250081215261062598151245693397072324323272666635397),
     (23130, 213,
      305150978121914401077553248174577812100934541208965879008705415253223,
      470636535858581870440347230313982559358175500526786396241708536942163)),
    ((249426, 211,
      331428502427780657241784083373415793725578450025354512698817070945127,
      905524408670925537928031285399887670333929860431159800406934723769968),
     (22845, 215,
      1779954773505853237196116885067066535730978964839579729336750994840089,
      913769518031929784430170373259224653434595319615629926838192573257929))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 108 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_116_123 (i : ℕ) (hi : 116 ≤ i) (hi' : i ≤ 123)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((15249, 217,
      3198955352259362747683930667023930899180830610121394707918608376379235,
      2545629156048383792042009062259947086824944977927791222915050118562112),
     (364350, 213,
      2994175184701724737015622681831020321319246580584200983222911094694194,
      11986666150700741799221486027651675123959368400213133961212382177730139)),
    ((250356, 215,
      12474712009515940440373326265222273306621499899837201092825861396526745,
      49680269205401128447608406104680473227621854940243984675034646132517413),
     (352716, 215,
      31211882368121911198507535030784832727606592441520763011343725041347694,
      38472055967121381378418556780414280607727807284264967160771356870950035)),
    ((243105, 217,
      965755266733796575478491236059338021797019709773660193984222175697342,
      32136175814558296778465505998955383497081636697547350347537878319867833),
     (22134, 221,
      108481250939093645078751009969019743242085989742310201270041136253744219,
      3221601436232287773829468262143269048699727119238302925185989199118857)),
    ((257448, 219,
      422042546137689320117764483193153339250015391285618793168353687730733557,
      554337128526603723143147328232566774717119534387718678747873794291647199),
     (356145, 219,
      137031297860147877112274117045753174749489585344233080664066207142946197,
      254356881440898920772372095040572629868543023267697238835501101114394621)),
    ((235557, 221,
      449745442998582178513335148848615628068378505487478343896048426717807111,
      3139477261660721734033252455170247492311680046428865624266268598365980880),
     (351330, 221,
      204340606241129535639066019403567690781657347177390486843888336113784811,
      1923261897153422386266316664046053466098123731462566204327850402726071172)),
    ((15108, 227,
      6026281364790487624446295274668632419721377583277533728208487945020951186,
      2551412990153211314608583402771935988588899043647947199008825973289172213),
     (358026, 223,
      4949901794052119694771137114530128969665302904350203961464139944689106682,
      15873092019088272370257859783678979734042820715846870991148797254496380540)),
    ((243987, 225,
      7842723930266841478160724088741681728369639644862267072619188111237505432,
      38470141489828965134574155275683850735036020448345378205763517742070882577),
     (361194, 225,
      3724570280150698169886713844394438738512929838020949799214008409038036497,
      43565965394909909259682748933670789565942962553146954394996100030580561831)),
    ((257985, 227,
      110423240734862621206229349862376511489114196793991967424960924530416280007,
      116287528203601450537657192001749275065799297254010955086129383206290412741),
     (360456, 227,
      18344415210487074518125894553417206094343438188287169093120719526101103403,
      107287146005424551067751585648146765232359652854563072832187124470177997319))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 116 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_124_131 (i : ℕ) (hi : 124 ≤ i) (hi' : i ≤ 131)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1024683, 227,
      370596655838135670973200889204309407311348305746397153872632704934361541458,
      708773970784893057636377340896749939174821340391206018402660167763304920793),
     (383667, 229,
      306955007578392634305963617455967575236590829060187889387694010870430293089,
      324928046209276216445062887252416441066471324958945625700673671264725241637)),
    ((242706, 231,
      379173295077357845842012573157948318706925774087667009959343158126276257763,
      2069256110106069307394125331639464958281945033933752008029191255123051748036),
     (354195, 231,
      2106677735847182457201429102297096300135900861310378623295106188131074268177,
      3171629440580963678127560292718070822216811551950792949295418716454975903584)),
    ((1016670, 231,
      1892897407787114831834628484448527012485145118312967721455047431750771306483,
      11482580732984062851024662638330430240089120733621682477348115913507816273544),
     (377934, 233,
      2794546772462444764895286881046219381112521132571201065614399063623214944688,
      2819760150657712178491036093027223592856672537131278521902468160559706960457)),
    ((964467, 233,
      11665056619744104448982390469298835897357868387438541346580306941017784538054,
      19988363875508213560466651895966402338579728834404020279355029903493487517867),
     (359331, 235,
      27389565389046790864501975636272602590049582829518727245698430928645959354640,
      64350403622961647018353328266701642053413952451987488953798915638780932927053)),
    ((256845, 237,
      37130314743892916455293490270419098687954157786819025400221100514570243063195,
      31503605014345279526152272181650091499870910271781526427722773459278488084335),
     (366927, 237,
      63957248832254493380382343949627953871088739878247561940215435250569635247224,
      311134298408383663067283500170323996682666254807810579456497139333244966019693)),
    ((243243, 239,
      231510405942927063260354271460190998987145245955162222714575730957456261619424,
      71439533918859469504283761640535534274760877593036808672987488787965988940188),
     (364278, 239,
      566049752654652599400639049018826284772159113536610122373373938138005133502045,
      741674719269167405721335897785850731901353874982308934131857518228398673943630)),
    ((15327, 245,
      385551729338777788692040477068287485439176554634375120958645110546212163620215,
      1688234348908952405560804461859262158623926070180303986289676790441273512693683),
     (366510, 241,
      368462967144090273985292384229505146757915490260828588130221957692975201428036,
      3676052896715285735457177344085847373383539721276878722754834818674103590875722)),
    ((1006170, 241,
      6112234512212416124835306648194432708694439779732096851563882910011353846744846,
      9537556603793191683542619351043957497130253911423412481567988739501184386891450),
     (374676, 243,
      6552204384776961331684429021372153160823707912339910801072318581745049367774815,
      176354963477393993575453749328517937846124161574264386229948082073250317065573))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 124 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_132_139 (i : ℕ) (hi : 132 ≤ i) (hi' : i ≤ 139)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1038783, 243,
      1016868866714586892719601494896210961911619865303620602221257432742594722612677,
      46435819935978681470232552277371623376530969032092938714157706588424636540668531),
     (24324, 249,
      38634696245493068508338635866471150748967908903486513875601645360286176809767896,
      8735422256123474955602953683668659711422571594861029265262174912957685725342914)),
    ((14778, 251,
      63102532075226590891845762489090833697003968716596124122890341171006223871151803,
      105437431808445997401406461072176969078542031873635003541494260040401378641990718),
     (353451, 247,
      157639049595153037378592565338591444245660569041189219364718239980443322811979280,
      233038324767513114030395331818235882421464947000934242394589941139961746660641947)),
    ((990171, 247,
      89436409480689009639585205922890641194284690959223441881364214280792351393054217,
      32184389402705888573526250598363699744784646296039823955735771535503212926288191),
     (22554, 253,
      606160124328663836863875067485047543539387743037377581286437283806907262623845997,
      888591929059712899580566298449245579412126868660798667487641309004560873550661104)),
    ((237246, 251,
      1297146881338226678903661326175578730864486611262425087256812676142665646484778555,
      2127000219391028242397629397967369710212179573800861817135286293071381095263051551),
     (352863, 251,
      1820224953685456433305559258228496475403811311865000723861339218453888312544595720,
      407646259028523801955927679825248427543758825053388643656645908702359550121366263)),
    ((1025766, 251,
      4268065404786259491448650900543116650053574159251877939283833143889533042933542864,
      4866172232460033609011657780636443492237235002962259928498295526052988849483707031),
     (372852, 253,
      3224152757509477216986005268867441980167656703716575199611437860127959333424972511,
      10837881692998139567282370988586569700992630531623556135382980070295795622062902193)),
    ((261261, 255,
      26506751567553092510222895746238588298122373573101110404883423932328812433300064364,
      26454095228661035681895653601773270900386730832278875664047906679730098898633722923),
     (23850, 259,
      28443074289271179058598007920832329998154571371002620854924501675424795417965403996,
      8738107010429901453628981510185173115453365841067105164246248855362946801870701595)),
    ((238485, 257,
      2677199088827756357701662436689924315481369121712777160161893754312151820323134117,
      14179038029697828806257027883464111312405186871541142879394829369154931872954190473),
     (352422, 257,
      8805624551244965611928434062647195416978785595048812251697637370382656948973933852,
      298987294706088299229525718023225849477404549005725044216123462814099471378609859322)),
    ((241650, 259,
      53894676644682272281187586806804583009881995829233558177471453014106143461827841911,
      831180928337516971039732786414893390460249381324968316475447317926383219873426547196),
     (1422339, 257,
      255961112273815868743467189690363738238076907725204057497049657536338245061669549342,
      106324405771396583394351729361725542869509159482507113290505206390039501334692294106))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 132 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_140_147 (i : ℕ) (hi : 140 ≤ i) (hi' : i ≤ 147)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1001310, 259,
      1223373105917526015308509153114180763531263565225834644100797571285858705572002125371,
      3396133899952378617293062384150922452497235978145656150031545539167787451729399624536),
     (372219, 261,
      552144844551296413724782352063116785689102293133397543065206464922892061719198743579,
      902395002515647873863991691921685613688325314918603751950336147889202309939069581968)),
    ((249498, 263,
      4606047945656821757461530650991591467193031914914401531263877623730455552483412239745,
      9753068604361114947656569882967181395294646736328433177078402472390843851004701530007),
     (350313, 263,
      2734736425249699335340636786077200860860033543798811050558758869602983169020266858396,
      20058771249891088073094185448469161487493543690765887271440638063477971485858343958145)),
    ((249414, 265,
      18771498330541891597389836814290115651261635523827530552467483754886492019419186793959,
      37628486731359429576162202604187488314304134089378253146620762710667372677054079270912),
     (369909, 265,
      19668716580328870451620268204403187547745128828459066547712911280763732469611071744017,
      75580724003050569077629079128926455936161693909098378805970068859573134819958340502671)),
    ((242916, 267,
      79903635415391409265177629000119401341742404872840341693875230374127627664811659890333,
      147977543618293089658466960644075463220776225887264741813584347949825577961302244940945),
     (1408599, 265,
      15445119636465291564187628142914540833175934548833219160495608856986633490947730168771,
      233018045066571898123726828735809416624304319615313527122505276613717660084383365666544)),
    ((251367, 269,
      188988607023388317336002868667635906889143430578283201133550123651294676064466747871787,
      94991587968908696602283903737140632553728883485684732737035558867086008043030609390744),
     (22575, 273,
      29064360487798893336189067342148033770223284040846615486528700443287468389781589438445,
      823748134287690960886848786253500933438645843040844291829428157212552221511050351443647)),
    ((16086, 275,
      1807433737275499611015281101352696239115739481653500845031794975597618024146834335400671,
      1151750299350350270998682456607995598668630719860023803954685830263038257781808239348878),
     (22995, 275,
      164232056163922583332564434201104077037757116257217209274617460760630007472362616389455,
      4877758647877341642344707504487465564187003419420401387871149994149083289874708977479951)),
    ((243972, 273,
      6939678113504794744963426038756050538837646666549467647607366342020202445481383214089210,
      12686863287920279815613490868067234639542535007258287515506871530632399849250978345480920),
     (22605, 277,
      874222675400043375738123029848707792135752895039797215619932660548506613461243112118212,
      1662172091479654156122671417804431099694410026699177179557086389992406421422676280547912)),
    ((956325, 273,
      25066927142518117178814518894936093833999917891328459829419727941260964426677198159746228,
      13548609402422801373145129987891409505257492743617127614881666579313246293993415472970337),
     (355230, 275,
      8794650399554773514929407809305640655157559527371525807176525280521772481437171520084356,
      15063709619466287725398353440985604412188572437270111956348678177690571290517068999762766))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 140 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_148_155 (i : ℕ) (hi : 148 ≤ i) (hi' : i ≤ 155)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((976785, 275,
      35022562776280340789714814888690931947382214839577686899578316062193595006521780095528550,
      129801224719203668454951670391702272289243090598124830597058674692542800822824471924901255),
     (362394, 277,
      125661448549301239728930387614222354420658301136894607115446382661185136218711728966080831,
      187808325625204650502258750408204231461264332840366189670937960236360892806802398800569971)),
    ((16296, 283,
      47702422982079203573512415149172735417915067089950057353358650871114192068770418166533914,
      68860945555367009146562685649945395578967899055875499663070287608744068565955474732247284),
     (362331, 279,
      663339801104173525318778608149152846425098867954290818285213106791447648609551712200811855,
      1319581809094809814256911694778167874898302438245810865219241967005347169870057461506994104)),
    ((248295, 281,
      1474589160541027947264152453017888087008688224982220345330487351119068774997732415465237198,
      3601704379331270398101484366326345895471828207483730492828049170126073087159861483105558162),
     (357474, 281,
      1283789418337965889405685212141488682089375714045884803235779854688043996625810691225059130,
      101992913928678774946167983139865496080612048796477802411343828382788811876059531876835464)),
    ((246141, 283,
      111604709937254670330425435289904386753391519948021484638032272920070968090796304290648122,
      13781232825068673076872355878285447930256378266458799903090917878998927586354364083290400421),
     (354006, 283,
      1127301166691398527059615073748389223339808000687342890278395877841469197573989782554967226,
      2903220596420330449390620939938953929713734682512234716364742583958783018093432733902476606)),
    ((14829, 289,
      12973549807257161486365165625506113198541674682974101651747434295857058604045866766572759513,
      7992675002794200366767046566119979800102599658287458847857326030102529357900356034446123863),
     (350097, 285,
      20877283351280448529084189055516520909063126371566286361262536079764844258209432328263769149,
      81150560440028518064921772472757313166010995245071741149122176654944217699778634399036900759)),
    ((976557, 285,
      5511633587479934525837489203285516024088611931316521661290124868460998384572688556740321263,
      77564310269869511789398855420952416283096092377149818459667339844828526706883854867945400737),
     (360045, 287,
      147394988177579173505470732989258210945993615308985904626688964521710771409627332772176764039,
      24089190593061883177975286602676765112572520044705172918440199925389404497163487785579822043)),
    ((15612, 293,
      352737680951349766959826181179963064428032113337743473957371758965786315771080068285155227345,
      698247847586966358744263764889175534132104624072995736839332526800042001437737755906470171540),
     (366852, 289,
      716997254032496459076263227860337339285283093243522527987852450898243424132423546962196497338,
      618282840763894084784837287626418644748710708874410557826267354066203274997699420086984752708)),
    ((937107, 289,
      873446091265813243880529617836076769141094273709901268583970212245706223490828557221752518140,
      3141628774596646427494403664485276029355666921724314772932447916604015017154951731053174689771),
     (351336, 291,
      2552664810566982082981995719547065538248942482259641548288206602781878166172087343283577769426,
      3393346468066856034396556907549221388911258362458737773552714080369187579096032393093845898209))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 148 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_156_163 (i : ℕ) (hi : 156 ≤ i) (hi' : i ≤ 163)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((243507, 293,
      2387415318982840248963745512827101770304718847658628402466240027262278220158219135369145179006,
      1791405541939840348144451981527248828886841297479567656560043214303324857477948200182523920730),
     (1448703, 291,
      972019309781409867808944460394489465547412418562091089755454684205927459022161693022628502735,
      18606300685867041027718721443350211561658185601115020109581739055098892963741932912154395660697)),
    ((992049, 293,
      9093427305012649298736992686480994827493709541980985781608785225918963094697261024017078339238,
      62359085427040562267701101440520648131334559917757187886279136932371472958254002274964634016693),
     (371436, 295,
      11801445464500293944461912752629933845598190111879211340568155339844739612722495677156111533252,
      23868197860038266622832437319989419811424342396929114123527055818507748836164674551845784625242)),
    ((961713, 295,
      18430616203940804259783040712064853367497172629451885761531062339463327615695279906810050636777,
      34423042691561303072044754573711043648844780023979214113925555250383109527079934815332392631951),
     (354789, 297,
      126872162111289095855941387703602971711842129387903519713936317665509795490993232920631563366096,
      234547765438617928157741757294519828726944923920518811536478965450753277655118673946589023814758)),
    ((249321, 299,
      31666138396728467417092338775918853389269851022818095861743851374603439542437483802969136112882,
      440288793902669789326099870383546083830650082748544046747362738296480524670904511162402647418688),
     (352695, 299,
      167616045736066823995954517559969420998085502271809127304306437523649130554860004746524479433356,
      1343084421341193057608575290956439105081971749889741098024565482576420062463980776884549729393588)),
    ((1002906, 299,
      127212102581703810464273145530910084321541160471280217861267639050461058722595995932856121259970,
      3733485937476611991344619594745523678104448101843720712203058931647695772452988496127888662098838),
     (374262, 301,
      669053625357466957433249221233814004354316400649044656805806582638125710647636602828003055497837,
      5022360624851353415036632644747510187390517162573644406847265188980246869530174693578742132177646)),
    ((254793, 303,
      4863394951114270144902382547576940982394880892090348323667359247883840969060929199273955075738064,
      1863836141504507834545595070589515912940472537017398070916881881116828528937528640498128118974787),
     (350193, 303,
      10306127676719493168563439455360125833224856263097478368447103118503521087555641102905887777132510,
      22328808459863649690379055093721828582102009317235336881194823421907349367380179995366588957850286)),
    ((244554, 305,
      21873413844986846409067771119727181593457071385333629621807597515556817467610754788059250519458751,
      24684558392664428046927912749680115903851427964383747239187103373523557533351203603235907376237088),
     (355905, 305,
      22608708630369844710957356739790614430274052620871665053438869459966434573598675244279942109744461,
      11800294573104206355068564342533093256562564970262085809014452421111222653761887791979351259140726)),
    ((1042599, 305,
      46918047827320489954033605769697181320952464871234081736569550089701868534982383040560142494329245,
      179426388368146870259714513797912950475018957455089729030259131325458763730416658129289177474466869),
     (372180, 307,
      119014989971445936932358940248505159648946101391021235622146232524610748000540772696035295189667593,
      227753279921406285904579050812608554545941000353203585615098026570989115894500304813147387564107622))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 156 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_164_171 (i : ℕ) (hi : 164 ≤ i) (hi' : i ≤ 171)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((15537, 313,
      276442795337458905745003227233523724770710580685916089533922503261204315346184443349136628828896567,
      967242945068316853353716528084560050360603147373754468302082671473974231851510339357795475548524129),
     (362985, 309,
      365567245250378968094539314181757931815075893375082960678293551450105416038136053815942008979178839,
      160175446338579990848026128331149086315096572725088679244634090539164221265084956142517485388521266)),
    ((240903, 311,
      249451562319032298675712864562687421733030893527565268954596967213421562883971904793401651994508174,
      2576371073527983404082897386622546349001934778126097611137229034050424192776375228703307515567522975),
     (351666, 311,
      1407066222664281307585870085966388170882374918634295952359228940989867667470896172178281304510422867,
      5038419684122874235025641399884413070230668237792814233385072282030429252292881581068106939858556468)),
    ((950535, 311,
      7411008700519856051182119469561047323163281879574228667319418385464415020807095489084833943469955779,
      4186254695672234020363441872667985196977168718074284026157993336682949714292075522235602712892460386),
     (1419810, 311,
      11710068603611297833515423738731108727081942481812411465224714121155614096902332047144301505342812646,
      2099409774370025675796438371516273359826874842984509297136426406695688175132063223554813484752504311)),
    ((255318, 315,
      11134800521675574563308896296429425104454650317128015624286833333700084053436468174858991049830535684,
      1663533232510999202112243057626924655091211875141564010498864128693727724878308389122257629543559938),
     (1439994, 313,
      14801479104528761342846036893978641116944968103335869829249520116051164357214154499620508526231219788,
      68651962849622336389635240416886384000041748836068873120273098852907579706940840541226732382954773684)),
    ((987186, 315,
      25386267742223410698083406144919274474566283065910533319667782516123284402047899446635821010925033093,
      250855792668011898130466577543079243786732698212106608293513566275475514958161290755098375747692722847),
     (367644, 317,
      53373769372575820717211479779055597196786109304380027115698526414239816102044273780489669121218659279,
      213935014564922492425882869119760564569263436871198068199091880092549984487238895591862189251563541975)),
    ((240948, 319,
      166791757468534546740861547730048671584543521108582715858339507378196953426756735282563237025539347436,
      290454195034857324655287222472231787014806090711314999291459788730422982823576078390347767155374115387),
     (360285, 319,
      253316654049962494783312997329766468959851316758671195457304356694254474815063798940418778640449427177,
      563299129217550411695922524279102004726469609321155680898342779726118697187529686001877359978982639031)),
    ((236760, 321,
      987637933681024264729368165630845779859538158599839912303393947862815770170570352403338557747811919621,
      99219256854119726464693402241592775444242049908814564739320617461496601772738461286121605447182970329),
     (349950, 321,
      1319768635577229895658790588534775068640621526414026517749958717995008967061123838095871509672017644664,
      868798496202650209779721485833715211275513204182767109055890008926273662183794133443472557123874560995)),
    ((4134978, 319,
      2097068062968100670392497087818463557428182802984260060704849391130649235123705532226479795996198444735,
      6099923550565930271348620408428826283000265416550540959808706279676454111516552220694047604211648025295),
     (386373, 323,
      10784877764862198767828906302709224515867316439995494489961694893088228803969902907076389764941848009613,
      18627822351070371457754525344427049177368820180262969941862689613829222640482335250722376655539214781072))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 164 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_172_179 (i : ℕ) (hi : 172 ≤ i) (hi' : i ≤ 179)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((247599, 325,
      28106696577987290197883033660273073054361511790043028773692800608115625641075906363572680457279958456090,
      35635846830573945300467043535525771474191996238268694998710760708100138930898091465459356702897395115221),
     (363954, 325,
      4078850675809868376965246466811788459584924800619829492523181321627289055439652045996598497636140789655,
      47054406029931936356443002164565555467163279382483594047476376037365618125027516727167917580901828632445)),
    ((247458, 327,
      112213096106823945275676305909310116716785251915654929588455174719468445293590468015308333417934195284309,
      182363324353331506514163073751037443883168074043405031754439943929400537695601583141668691643845585990442),
     (357513, 327,
      27314799966701259301656155120849068973316409294001213704630790281718654165131194548639914247242785555544,
      194241242238018031997244271467900050594756934101336507773205604851208694200713321825081221547561980537652)),
    ((241017, 329,
      47562013648155416812764989538093646382398050893327885636193049877009308446000488132226899865674947220137,
      594638722765583138887728127324157793403519222657225457508614989723215118687552193162691260398977264092149),
     (355212, 329,
      604954493238045509053634892335834770796381459965713989268047626819855028510412570886788819066448665308718,
      496235154719308396174076819920455760739648105538604949677031170591397327389740427394629970645379185905774)),
    ((3897333, 327,
      609269139969972148289795150764112797710909153705137221946742817229361290686842135049825334214532316861464,
      2903806112615214591307650306304837181725426019587722187851680053041975975454625262402428232301268905335025),
     (363951, 331,
      691817975981825094415161315147497113166806896866632821212306500979186913794403088147412134911517757493613,
      6350499676582775415583261389494986029785764869677588725830989635044108322622524830621397674722496100955730)),
    ((254907, 333,
      6221512656669575968021245306971977469867225743667012271478060692584397034419340548226407161676922075900435,
      7074147449897031436726652614575102237689039314728305034466054968558290093604134245108578193067460602258730),
     (354375, 333,
      749043615054905209597517544320396704578732747708638939945288978666272097179698072715913783786417085501649,
      9682273354175801455678730747094938781020365828431263155727531124603056912661516518461004957410540547363735)),
    ((1019190, 333,
      25493185349610263328641916666339613740805916958745847063534809832637385567446917865882243792398594772240088,
      49839016746300049483316422490380038303547639132752253670234776086643091702885311359158907043830809084014534),
     (370188, 335,
      4749273217132252328909926082322960807393652481470097685873445561533334404537327055282435207085668904033257,
      34582324530738333307530399019950870434610982400276931479439787888192966173082006800954400771803209386405423)),
    ((972951, 335,
      118247324204414624371408253949098029791805309197814195854441336063155150985444945213990212792985954227261242,
      87090067006400451228155301952869360618443143981243691810878444416199978008078691679776942097713271856056344),
     (362100, 337,
      195001864977084128341327302784517692193322668409210692732748874482744908090474922760861966904898174827556104,
      96290932481015002359717566879872366983285127620176760896572938898337207124492206922656113007177477550457574)),
    ((15123, 343,
      199759637707852860594807429751999097455156611365178880519583417691229501691792455336206887712378135621893097,
      913708418056199953836377577310575899261434973252246981014083163096247344764012823893399362816901589863346627),
     (22641, 343,
      259261714004472744116977616809963753165970188806223873851702805317394210134735501542021205466666671838723504,
      354424371384877158367217004982281505807241435008020914570344891833016163345751759274718848520242411596845649))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 172 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_180_187 (i : ℕ) (hi : 180 ≤ i) (hi' : i ≤ 187)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((958311, 339,
      1890598739391534548763709656011135094915668998672550218293536562533002741534397861851052481288085722847864020,
      1625812750826751911021371682499656962228107514214905679597108244184628431706340379122118417042846125342446428),
     (358155, 341,
      1918605883280918209458562663305156719288588206463136041632677689721779812425663474009723972040876659367227140,
      5485692104347951750090335291949754023491105378710927224349646092932002304255259625587267501177965649180036621)),
    ((245421, 343,
      5964679143744934259354129394016929236919480874263625103118794763728923479008010139142743100009615622445283901,
      5445996204698163633008964516397450141716109079039588640892083619945842360941432754682294601228624280114569334),
     (356526, 343,
      6800734750415150479190055156618847175395126162283460131864299012430093812758155227247650113867151389639724857,
      827967849330462293290306981978572775325754847309035905442097555461672318039925606792953980133775807444716775)),
    ((4160517, 341,
      1033300498406061981880987852343813883761043697563122147063642696572173258540999615328406240049432871775075946,
      52015460133103631374415624531115189343437745254978469422750184902608514328850210787193556844733423434544647198),
     (389922, 345,
      45063283238941504043447650352787901136479230093967074718873655531685593959663914843754041548736102265931494585,
      62305092865807287072473449704931582165785462932700553945299987945592670762165116266291468574019523699352139964)),
    ((243510, 347,
      87437778002013391687964883828668378305505291874025351104710174947891859638544219682546461950260263955726198560,
      201060824524032434039550676321861654873051460112737659602715784956441489759959712929022365969399274423875659309),
     (21858, 351,
      18518744751858587414430298680138413591040851715553431786746652702555044559579134359671253958156618257471946012,
      281105943304389180866835375736096972213849046751043078387350921478190824782335581668611879262246479123045768155)),
    ((939723, 347,
      63908796667045834011673102026826908644730786626244016837715786820078484782188517162537174991436298184356274810,
      390129886185354340441596848420859156528810676551992017164719553079739676558720942051078182830688907796975970102),
     (350835, 349,
      524104260485129749561082929443492050431095313000928805513087705964658376416556276359862004480446650691358977078,
      959435788404338936719400046000358568483322314986457025388921493615324456658667423725876372724453627387390828705)),
    ((67007265, 343,
      2241868415896159425559697049061294780103395316664545294840263178547164475147603120521992976921784631239174992646,
      2524752511834730628111921690821573896885982397436591093706828793665738797031441919710024301603074638512604188275),
     (24531, 355,
      3217968801116111093180533680325861763137313670811539085695274401091363765435770935477520472751899464265936586999,
      4856502954020931351684340452275392586419507210547130752497182565464851821755476187418171394353376095566471841823)),
    ((960045, 351,
      4626531763403522596682008006268216954363974337668422809726242979802160706145791401815574072773998523605416323452,
      6633588903332644376865152445869572094402146733720819924435302518925432258026502491600733125905017057119385084252),
     (1411353, 351,
      1915819804250584051905517574171491374770694180054451849386639762167097699742937893988165519653369609344183760559,
      17386112771947160725663587265325233570774779450928598473337772440853749907454619312904752274628127002199788063210)),
    ((243918, 355,
      5984823959829100176135408778217888509141805307342496091609813379041966397654805685302239524052016797928281623270,
      54596779787130705757147381149178556185974019515243577156844313632909869274638613135123322487886286834845185872877),
     (361911, 355,
      24117260081842898669316850657300422800425422755108933624504528181351138491162211428187099453932747306853487805411,
      63418883280928908995026271206369719820522195952015573149363349613601355234108197055866458809105956976442292272072))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 180 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_188_195 (i : ℕ) (hi : 188 ≤ i) (hi' : i ≤ 195)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1047210, 355,
      151263770446293038431351754618929265115705692246615818353753319687624828005429027199141352806416565156773067041645,
      61930613754088678419672089598238093183112537795081087376829169988855217590173068010414974152657981855760341471312),
     (380865, 357,
      97707517891757718033145690503486130832806601685513360302062499957671780012645295509363365425498432089882356926006,
      87522057761856748736646254036097318479064634504763265221013464595164778621578041846503941614740190732937022235186)),
    ((974247, 357,
      446187684244902356741439723441270908052165956717015681999522605781485608857911880377018321347661028057658181592235,
      198756347771595420643261156298203455240460568620934190245350785769749916979423043052982170584645086428763887057461),
     (351303, 359,
      686327154105814857425787224463295925848980734379075207560471308770357082596668834178646735265072654587519631656155,
      1552427814798863363676157455325170730526939468607111416612746845984310807095914971509578475400884666232374191360314)),
    ((3862695, 357,
      966549612237117105637044857914432048055726482857204319945059965455150239444487782961785850438460387002793258837178,
      3592182854104840074594622975085000487320430661979260549158581192694099605764295951181273630833694883377883520480778),
     (1430970, 359,
      3179384870746589103853459273635853273351905739560311466958182218985634617464139724765410264839945993486220298718997,
      3537712028766890986260862136136850986832843899771291041800303154339490192598404376147158659527919866583230435688229)),
    ((1024425, 361,
      6946085924606109998659522068721543879173045754020704378959639546837573642634160642499287197847870852335360637756344,
      17168633031173991404746790224306733852150381824774907134993090873005623794308932639304580969936122729679577629249394),
     (382575, 363,
      2086403667756564551593892009168654515150079188283677017080246858983948224041591739135778508472402145412009827021947,
      5993253059205817268208800108174004891162837390295491756435701561510235137421683335173013621866833819756122813142921)),
    ((1031685, 363,
      15987953221794087626898851150278875334428740187828615342191003693417724678316433617567730057117030672272070345093584,
      43266017512386139286469090958751803380087029884566233685886373690180563977834568330996685168189314922666524162403936),
     (383460, 365,
      8216290881228265519408463251318491544932493106393929964928700923444956163392162811535060403636413579718621586268850,
      55243265604663785393365799671683000970907339507061980560407755741424003451844243415157189048743282677628039863683005)),
    ((986895, 365,
      102985121081994893578956665444071132537066439733720950581256592856474725350517834615358845976923307766144787379751441,
      252540177581031790875770589599736990247201504134003440146355997614881488492297111977072050140196285781673335576141895),
     (1401834, 365,
      119236077352770167533138468007218480064317751981264638044991583374657407967947764659766209241934117699687905105048524,
      181534410780425777640376446132027160964423522898620044909231779597956240532166586428871374637188723328586202482302615)),
    ((958101, 367,
      42449650985333512717018657136813944344528490283781309241630995929562725771679691888647196723086451122587071443183120,
      140704827497904032753506374518962620250511326265957901394402045273301335340167803962788714682548419647646532656454201),
     (354195, 369,
      368123813669285125810620539708233787434563186366167745510995096521384301667425749699236995571578882031108041599976396,
      1263961554343788259396061490176494848342990163063659058556103764829767100517378483368639174444010891638120180015841216)),
    ((16765137, 365,
      708737048487429039162423391726861013678686359298920493977519415976768478390696416772420433432710059873176902266854105,
      2240480132018115664997688928915256676541424643038452103211207747271784379200823377254852384945346098674099882315618525),
     (392841, 371,
      1077323679347118399246952783056733816647198078564016240078495063432687814126805570655256105455632763402387597500218954,
      5806882200343733220414146490221532126424245494058309861869750030305175813740095508377085668998118847928944541105317769))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 188 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_196_203 (i : ℕ) (hi : 196 ≤ i) (hi' : i ≤ 203)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((997530, 371,
      4543854951476170813454694358834193494378044229413124845908869157558320682498558850553117043305111067235781566737064012,
      8309588028580740217724090832416544061967701312836324937129778994640622055748170016678402266023202272337735152430232754),
     (364977, 373,
      10378488031296635840334995016482449384495508578567378671999935189188464712089235454844941735483711194146189619323134411,
      3186129783633114787033255586799658774505613106257667679538569711410409718164463043942782827963630724798572920575670911)),
    ((237708, 375,
      14156002216360684060352223431075105961463126919239972432988810633296284119143258404974918675553275266460716335655236426,
      6385917186121698586099505519643697390920659175514329083950881820610832905228981631065455945002406731150593889179592942),
     (350490, 375,
      11843979870650452299308614809294123894469486559978724065245682557843176558409511784348001760728012539419555650282248683,
      82104937360824469750392773971524778420544630852512565941641912880868181775551812667216556654853882622976999066072219802)),
    ((1007685, 375,
      82971939117490627454129590752644501834563589365986184867819215302412973448727623557702170779759026183704891979450612577,
      16559251212908024491932178240981519781654788705939770153389791266660266530318808313071716235921374334696148422094384534),
     (375405, 377,
      76707294522837242494457629762872908125458929655792799297298123700907018606794747982443452856016715043315889600823128645,
      121130608409694356284616625725976138469986766379989717768570880428957216854343710070057996774747530305229589932250889009)),
    ((251598, 379,
      269852335782313732180247920318106337063349701437658583232158049795853028065121535668824657539668412833339326967442840256,
      1023157086877701677534325985446604954286100417073279825813644724221258203509364673862148318398014757273650748936480103966),
     (372645, 379,
      142066636472294290077446000785006038694744529876346570818159450665706168209661606235043277890963548934347925107038770933,
      913794491108257559280729367644266429288699154936018236070755048267910529971230335577396091395856866966229758880012124556)),
    ((966546, 379,
      446897151008296561567364811333505904590740563454250618992818151738151128556447812366910299894863815679808704530874872070,
      3102396257674607572148492441106487654560684124309858712497184216349865885091629790509674867968001007505330559587583592969),
     (1440798, 379,
      479791627750203867299554179104095706707486816901383503385774349044203830872526922323197175793936227011204754364717618551,
      2333703671690675007026335254030708126076859936727831640193689384741688453723181866462416352661900157094357800084798823323)),
    ((258846, 383,
      9687308176354822947787416604099170739250061956824226982563598140657044000949542992410863116783354311875833296968791726512,
      13012471417864263794799728649469296558729878434540338381328822671263254745759055431672540949466039055344301287724303190305),
     (364338, 383,
      6080051575790150116946048351211964917917705650698513177601931168994377710968865213529208297441855099048326037309508347001,
      23582902733068144322123619413865318239460743079007307545532595195082209228240373841312401813976235642862660147984076849245)),
    ((955035, 383,
      1620570277571191558060394777113487176922372085260973484982474979563413502089563918226501485964208271376038392005562302605,
      38009309645632737126318168430752597559777507083014424705481277399818322812980981927387793249565926825230713631259994070776),
     (354315, 385,
      43681140204225687556759703848442366462456005292249303721003269321222925615546241832327318778902577710943063470789862959098,
      79966928329757699530637061349244873261587797009883206858290705545936874311570924182870562607048820852995474505471873824406)),
    ((16110, 391,
      67279228768655373769455254163972163917812223449292169315382428088316138629384241625855797159450617001930312892977438431221,
      75791114472279895963836967008224963691012413746751646444767587265054562567894794401807992836385198057282132912667020690618),
     (378708, 387,
      77265485604703950645348052031239566345302103762890383730652083237185540316916322256465415515583978189900592869186235506738,
      383546507159006241345533790544080542455787773427401353845775696736258582445153913927547898040823903851355108830248408364683))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 196 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_204_211 (i : ℕ) (hi : 204 ≤ i) (hi' : i ≤ 211)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((998865, 387,
      178187743267627207321582198562033392355972437573648696028652659852358300953632167656188064345007034409960781764413341237505,
      812900562984205813031363448983772443541119403962077270389963530627400724184344289210374438426006037050392152613603652787221),
     (355080, 389,
      491084641389004505973889120984726111202465185529266434841808354084609483218984111799647480889386880014590432208064074255215,
      248147989471239697595631289550480485722853179979864784448440718556549115548798471210424833696861965785827585128448533761437)),
    ((1039479, 389,
      1907240739271972574109784699302363482276822816705537017950529055374267805384096414012776311856546097129769565368532509645909,
      3525831684051225351212356550946963937071438492985233533169614100740833387771727445611525637673792067265354858155250705991147),
     (376041, 391,
      312408953970048312960359071324270298055038222086738789890472864893006096428376840595394215909082818879720228139826635609229,
      3536292416414739872838984703728571607632373596697544329659507101983355682510183066267343016646685656230489573857742000047057)),
    ((256545, 393,
      5264284422867604549218562567607690146694386648060847371669966343215778921734345065570087683843079803492914892265950134376420,
      13485533721483080978063398414472543402314216201733873597937765465501245636359214507959738759690689530804229561313643317108654),
     (367455, 393,
      12056113221527850350702937243409684982889511164819628060294430981291392813840413719255455553281339098545699042259728356273341,
      340194424488172285437937398316846913542122419749543733053594388847483571637582384999292093390406996236289452978439610112500)),
    ((1037442, 393,
      10582142668981870600062515123021309892085224869441017797986594484755387823626100294854519747200599508036530785629945103535567,
      44641101563388575588978128890903940928416229151191241360469829398175662307953010772588449444880812732384742943314194616822013),
     (384615, 395,
      27528811687436437570288113627959359988903833495946460899455905231385022383329623050391778491114101185948558108513547436876104,
      109805574098400087552945770211281287566392244882060527818839020543286988079458616345461801593807938855774295560590432168189905)),
    ((3974529, 393,
      52971378286404664618947198604254865712271693719805458684830852416721058815524412486976306075375857161459329103672270480244689,
      300214285268253473751549825154870048343141929554835314837099722030301051170872324860758007443730210341994861482898432676467056),
     (367389, 397,
      80622174786542646380595829480035854830136432808234153151102729980721925673660740591642852321661589101205581378736468100891659,
      379642478518932924123012451895124662429686162494337462828650460968070851162835840385076821777666432563957874966531718786363255)),
    ((237405, 399,
      98577799375180303977777793059130860759012617732056829283944045738964487915771233844396415663575158811870906198349816643215312,
      753498324272885490597541177706228016070268431388282550027978861808557092408678389689929850327562866057354889557759363660516283),
     (1409625, 397,
      154128340065964603913177191413088226681564432891218961894592584971988212374557698085025275457588400680278504450331833626780787,
      97219678104091483046895362810910384987158206149369385990596105882806380525458136480785006695067263935255323043914522244632702)),
    ((1020558, 399,
      680225965051860779580724281203298603658296931945847724610743129839024120029410693208002927603411948461426791819617319080452177,
      2947238278081472783348385496593576599027592043642591942842512761859497221896087360694630268777785513955327311362439515527048937),
     (1529046, 399,
      3242995339058189796708530335775877907436294383383873330965575862135301659298418549340339838061790940084095505974677604607503327,
      1983975429137515455953153278822907513765540138664569554599958890654307174414626872588296898320022150517938902192060467225393492)),
    ((259080, 403,
      4751699159798802866985352945269452901103577826285559730987026182999009096292703127804718756256071443008277995579070496015759780,
      7811321649572289608808355019441480626029932078203155583794451491144990443912676433527655829414480789496597379090695817627502381),
     (359913, 403,
      1437347240034003484178666738191887126026248503619587825057458250871699724133590583789730869899523679190839296668113957436826506,
      27538050813359784603966717887858597290268402367308224559465750428127997625967826078102265801948829364819333687853803949981996924))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 204 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_212_219 (i : ℕ) (hi : 212 ≤ i) (hi' : i ≤ 219)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1017258, 403,
      27048234113552181239265409676689434305967996732951843344548666797610837317708861951519512778262190261324835113125068370361951871,
      47480901074311714842509291062487453468549642863130365304568406147463759158732547299796012655236084410919007971670467879440769556),
     (366870, 405,
      41646979689005020687991718426624655080793997438021501660021401385805655872782522464511680689000692021742579347610048099716165829,
      88061668710601605316275246465044371160779775217416337024360320130370374748639721550769758849352270580398984301124162330617174099)),
    ((4055583, 403,
      123591488968224386675817900138341621554457550111964433372102974411461519253724465560561308659771983973650944993724759360623559355,
      288040282038822818556352429312179092215870704748398115972095583981524488629028845723824512247595303683368363078296735643319569714),
     (370263, 407,
      117510388110833753226228105085031281682422792414952520440948839972954546820890790982950037334602673941739005978239992723076459413,
      45966535891328620485114034840307188680792512097863270107671264417365549071347201672839272616558825739325347185539564180101764104)),
    ((257847, 409,
      440344469659764656136433149460982380196820311468344090624581655005999819619703422277998322895958520000873935286281577274471465893,
      722634947956739646406104129634022638992303580181582953085311182954651911795901692163858789303288289026327681314119906548298922913),
     (1429143, 407,
      301813440537506538485851658454437357362826325744232049364330993172226562049340263008584340874956147911122516053311350367520205767,
      1426797213599760050058557734243185961626333769096540082055906524199148365285605759797462552894782598647259580764530398487303993760)),
    ((1040790, 409,
      1863361176034774063838164434877630661150760665892248891868881402904156301581686631395221596346355839399652759207231720416391386189,
      3643211679489720649039304064439471207888968558583641356990017589139977336161361720105791899127072480223591731569551688294858342941),
     (385980, 411,
      3888402463991205308030011371152740562830900920197811362317862304396329461978707419339974840467726343319745837186251132361354551813,
      6501464439926333831260633203144509206844212735092478471638237647030920957927311362206329391441703814965689845703407428926608671343)),
    ((4110477, 409,
      4218030696523338753209608566510461827349990862548452339516372941770635689311964861890253526231937901662020822090573303434552002919,
      12377818352308435358844472958094461859462073346414073892785769874539323341907946413415045878027246070619271888316760075018940611946),
     (382905, 413,
      4704449201150960136310338558149977901222216157159323692337759621427319163674108513967691467837336112155324973457365917873260482489,
      8914162984122730601538331919091948592972065437394693585580517277467772457417674206748887321130914713275637998935154051438075167450)),
    ((958482, 413,
      34104797366078231158246990542024290295585084977797469014139248108420443204877953163606584380164594309702732587444692318617049817551,
      80620286815468499760495315585986828266719040506922146733601308500663800460083499862162642526579300072250190599510010617245873539850),
     (353910, 415,
      56113413000148768144291239363429842955166557415266084769019611621215563447694805529058565731978524252454147727804309746229741918219,
      112542502611019140736840780897105990878613209632489298275044104093100062247296163375076854191296666491227164839306395594144565446384)),
    ((16761726, 411,
      72590421087755379932670595261230086322117450461887201994715902637480566165230113765465565880608329295843184163886644169801861103399,
      343830567584811528732117232901200137562901854523795571775311042813000480002316723668116621367224864313887489460376177693243885940002),
     (392589, 417,
      79448294324246313979041233922948934810735924095272196170533055761001415071987847378833475648010061609241664093306815293892968748544,
      443631184564832013781031254706351031516423012226234721411041697819884964112464066677639109925981521360274648481786897528809165990527)),
    ((958539, 417,
      73124827386139199426910715648171360388863033224268923806751472782503589587929143653242581714657609526791938823869323085623044474812,
      1112200231885973442539854492370229503159580904898325147418562212819743671470639076564715285022570578366406476861534495114693853425425),
     (355986, 419,
      624192127564533382989288522891917506219591794163623710747002261995381251948800103684056120462217525886221624737233790733447043329787,
      119052574015883995574410040067943049158456603990810044285073184640271869105300774935508051597986722664052573733008004980815657635919))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 212 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_220_227 (i : ℕ) (hi : 220 ≤ i) (hi' : i ≤ 227)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((4037415, 417,
      2417205724611102432857594524914012120926054305093107909836947560954467508841837667261385085558260424155791993335965774088952828312907,
      715233560091352279474234868341521948109155689640573228020562944430712981321012052394582174356375330645672522093261268564087964805732),
     (22944, 425,
      3571499857236956035617516282701229669268356312957289872430477732053288317856999035294285198977640979065698678376664267471513563403558,
      6568827231993693651638068913462373161901006190560834128456074378306125373590093987263825498306771012332068678250237796209712171893475)),
    ((960705, 421,
      4348319830383317375038046265096973035092737683139299948798474043994248022517140564973394223107820627351894389580565444762252595310149,
      5507514334951979476421457958057529605242937148398602702722344451001021484284875522049974913606065291259948034370734804895290879532118),
     (358038, 423,
      5002348316847908743942213570426910817559089566080030951354261819663785568883995695148895829749032260694345404453028151353601008934386,
      6081724279744686568034136422034933868107806155979839932518820497641091091240386115563043915557212176688461473475509442321993549651828)),
    ((245970, 425,
      34731216752351224177330261495722146291789155577064043713522259789716340022112177730901020974084339709679510782100638963590460751876129,
      83409167939202607863088810368727799944201573789098066852641244631386161752777952534243128888295528272711619672126049942285997440175736),
     (355209, 425,
      29918546489756269674790172357240682140930904009947536671006756853900395780449818119849009303312950413221403042842319270763131527641467,
      116053425280828905225943620431987513097738776902166247723421289948924201434590925761424057643935487314979435204852740295223367341318638)),
    ((252018, 427,
      51272650457520004089793918019853376825876367148684757211550953388398988163738028163845809454094259984374734372198398197335622343927413,
      34444852075491030682587936574594944893947410602657942831780870552910016242078358016016928801187597498850360470133196147899857876003609),
     (370020, 427,
      147103877825786035142083417754899054990991274076385362339727028291346203418646605911757820112703056947480568932860652789907439920187942,
      17663870816418274401177195411611086206458323331585105753458124571237623531050910200528564779841936421208871200980036415959697664582319)),
    ((3911667, 425,
      380348092222078627280598949474221480634888572355880893315454106528111690418005410032265598564884952306594332066299093386068159092947775,
      470779491983163112952333527690334698216328845549333813288543033551929141294986411743242285348346813172932276808669937373007332806092500),
     (366120, 429,
      163786633860764197158297575524606085747740524457536603616308269603633462466887225285537344704952824903450628553468785739009274844452700,
      528804455687299352637328847251595915389752473173712683321466822637130633420626327057781120667471185164969979394848018543960191827477350)),
    ((1039149, 429,
      2628287566990277075401349722202647779357457952278566029853119182383286369275777171720963959565107135403922602299373159495823441748342483,
      1269783262544801324091137680318706018639078508378095937056948837977251312813886518709042610500119576284847292992594563562868774802639327),
     (371196, 431,
      934747070650276931823569651409401949345896745152611580605030147759622979212795794108598083490834495601009574121683588707807698040189215,
      4927960176787779595928510507356549735396916270698124115972373436543646354929027868988338553451696496658380498422322717746857990559968606)),
    ((252354, 433,
      11187676163682347724996692444507436177914305901553627265314829157524905753079514185649710630214316388729121579387901002718959436064553116,
      22114784505689001444046265889444300077953214240046584545327646818027726097096647354287689731736227513721553431414328544455972598655745880),
     (355650, 433,
      8368538146113018013326055130490801603518065720385632741616405224706069697447780805367189524691965468032240353649371493926107120432360868,
      20710851050362441351337817992848348927857375081409875249974871637919175562336471569830259278589047682814272169828818299964095836696351362)),
    ((977685, 433,
      8870306935766304952338196497677728014091061776567570915573236570944189870291214856738088106513726031288759251874114459715749977475074,
      16697174031851440741996460088583683970655249246074700357082898362251787110788400041275311641524930995309026617254864068665944740395759367),
     (1458747, 433,
      29253149775946671952002258844825144218086125333918017399626285208268569040592856992631200808154833304778006494693857763231524523263775358,
      88620037904844859555016122413602361751604490958161940635663663632538953400774058119607307407535379839311226167020612921228375945369749418))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 220 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_228_235 (i : ℕ) (hi : 228 ≤ i) (hi' : i ≤ 235)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((253362, 437,
      45353836761828762544470587058624735430402875139423512561928402053552421250863596885971807304548607192238784172249193265835374509890385738,
      195989318788242992309674212114134366282879575592114964637400482317668803709931653161075878737858415521388018532272406992111486046333382652),
     (1438095, 435,
      82488102045745545708109209936931706398930352301075366191807296441823207209017426038774786414793834680866570402818326838810785647063273890,
      454369400689857416130503520469140078037531193153203214111980355530747068924369843182016275838661781827927643232630227443545982181298308681)),
    ((249195, 439,
      634718853411910101192481831217849550686440232954473198509919473587460028643351300558781398202654270786289613692369360098297777433969785418,
      549432528035175047031326611608584101244182272645522423434114584615691236033235577174168899593815667355916608324072807373347636827815596709),
     (360441, 439,
      36146121116542531186326718495953350322149818943075954534457111428811874735354528385613592945612087641313852216837059545207871111424323098,
      219667481573935604831137129861767366342078663486435386086295291094938877933785575842812285788735472856356194601540107097064260136654543324)),
    ((251055, 441,
      245219860848279070803782231903926916175542431135600468344575864761107852288873448732610338783787869100023566135902688060238075336274765957,
      4487907480114152229284568652125224950584617358416400262533606775491894585124324592208362542020241710898306916704768922118134324752771037787),
     (1403661, 439,
      2073007185337432212553761720197718765110355755855377168268193885927627443366084273198981484172502743382659990512516165350237130724095869445,
      603460159932810873715648542578409219075572151890884349771876465835633157359915656503878076930353866013664860000456106054744035091800622122)),
    ((244830, 443,
      263716808901762778137030502711881228325958547687408357070650526168789225912687605896892713909189469591249160953220206002935338979738547120,
      3311737000872806026581974423155263014845608517086126721695213779828323098388255821919542538746887672287953812678121751595876955882407542882),
     (1418895, 441,
      7703357743418783811444965202481700406008900518590370275391143023889104861764580498500937323537722070532801804071653118432832539454218628336,
      1463234115725543235470943873270057156339005823310741689312306448491851633622701685478416318100103094644649521137762171408848193635152494112)),
    ((993006, 443,
      13960056653277294538010189760479276824064767186635030371097651221224938841461719269713625979967301274707921830937565952522422412237438616919,
      43683963690234779701045105177408722477803626536002412551116217327494184163224254176276287655695830093768166411155245634364416403545890948859),
     (370875, 445,
      28469114754561886374683094287746849659691748409700721432661585573582657890727232835288513571302130562681649795858762101521206799420837160418,
      131358640471802879037214388219685332505106626944185895795090638644565012870720023051260734105089528941732869078117737199416194188178190271662)),
    ((1043634, 445,
      101591700013525864360635255826245786557637943648678972958444078931462124559070235559203294279763882587454731815542457285318770347777743906082,
      130323128603479971028575212545796241942193561018128304709725419747259180348640748955611007416464927362547545840762565253080624653436555510826),
     (384645, 447,
      256072125727709247395486127608032195686735136868462611840009943990290067589000172730016815249398618753606237767238393274561561397521367390787,
      109367917181424379260618860454978408580814829486964315309763329060552093118921152767637449316190992771369046508508555265476376438153053339184)),
    ((965271, 447,
      494532568242728291665424466753709015944517919379984137780295972705544613754878104693148753163504225582409961472679259653928989913699575643848,
      2192215817350135569032488091631975937091855542987877513239517580871493405643925113545984576938583699239162273972608602056423284770525078408),
     (356412, 449,
      727341353349870360909372166718536331469317873093796076930648629193872346504246025507799942641274230243102581328224360938039931753487823939700,
      900449173438092526900186343827140199713449418349192531473997981503441676569325370794228681888354959835999025447157421750128010418771793778531)),
    ((3752601, 447,
      1321063536924850697938806077943230883305988845378399749452609493471192541188247670735400505835222296005617241407266652953990592086261231951498,
      3978380944260386471768104348330150106393832341179530418168017603098485182435962415485725294066226913835153856080420635917150638739384826230349),
     (1404939, 449,
      3818723679854320066765742261985332433155718791652628186297155690857676856564357421888982465643329153819328572192875071322925921535934078743626,
      2289550385729376863931867179504071272711924933463940508682660124147280847219008053701287483733786645476308553507210389383212258402381135426670))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 228 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_236_243 (i : ℕ) (hi : 236 ≤ i) (hi' : i ≤ 243)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((16716543, 447,
      8820992939151905373703710578372039390566894000874564161713400527975258374254283665427660928686638906562751054756779936700751329521002167567633,
      1541709751994140682209237075501116164748674554974205185632965469702821280347816400412821215504383822530027616246083937235863227498125914602643),
     (24369, 457,
      16147858207888924727853978193958625442176522326586186330248560467570159094902546351398856145024157002207024953317501595168147666491229646230913,
      4824545174655184088603403381664203200907999342869526633331713299310261098474115050133690480000254407804755911017680728079136985556096874904786)),
    ((1010997, 453,
      41649097261423133202984249624239514663569407689013048279418106649129952089497275950363666628830477297372053982728047765697670514608526520104761,
      17497886211512995525704187040697432842992932801888751230419274308810374577338729999997394730129634509074390403148716534727216773890242850283666),
     (371400, 455,
      28557598743078725354877419493952924350119381748622585820520368104140165023603209909412572501360617352222954351757522302377644119187791011901993,
      28150347273975200355305202787496139947553727052162236867588172605266010482113374165648710756709673766374690572771154187978451105142835902770583)),
    ((992898, 455,
      60943801766995215855706681416614990712177372997223201383995711011269127798648937213602235099848511809059548068609080941556683371684133738686807,
      349582215770125071568928601758811604451067659673075469662299873376803051574336118050345239431266801594398847181982219427825854946124808092372836),
     (368349, 457,
      128677196884881313765633684949065836228829758492301037602812159595438007825552022864816091244805816776815567118735945014334011374985666793797369,
      369318895047724114089352209238799869231664768337825722925247997057278119855474594804021254031035310660960003223587403871244087446627925058986446)),
    ((1022175, 457,
      608359742437219085322148130714723560391734621988097150016836596932019070645809902628142245526176681704151132361743071437440228147456274360675415,
      16201390344915368851193025829103560604846575524881238172074104475970857261719351952964837016680202407789610004997849412208351424783304313959254),
     (376266, 459,
      1024221176041499026275677731300190930174763880855693455624671346178856508723307454721788516693842841632844996389694817854686504931916887989558017,
      472616966131827556872440921528294537666013264369661300537734126843793089248272388365928328612393969458912769830822764106353807354253291828950351)),
    ((1039353, 459,
      307721066326839078852401339132129182938748457597615508294196376345991454437079284136276077767863035803526825400329598425443547665003984168197914,
      3950387750003566428054260001387872048093178063263250498005918431448445733785400149127996731886381749011195128343758797680175807735506762726432020),
     (5751945, 457,
      1845027296908012844033537561185506855234667676428529755455761793666294413828680083708006740718435265894672334052164162457317079034629816238362101,
      5678308130921513972733220202504952492913826996701542594083809305369109500568479944791572349657195658238218632351235291539923783659504812882953330)),
    ((250506, 463,
      7355280145340521455825761365679716941430072241088828934735092693984917238057199980248212698253094998417527838774820410958283130935485548143770627,
      19726899351699792722015726265782874171272231126625180769006954020627192074992836811091117093293812026193617896577319416171106699158850992899842100),
     (358023, 463,
      12445495583154514432108608726128571439393714063790200430737973371365090869128029079856099645918535282117239568525883325913445858256573397766466259,
      25606674490526304593000680488452804485959658726007843996616845069475329512049408374712674169394066172419469786945544714293990778389862882689717126)),
    ((249237, 465,
      42710760007164265258092426173027541055799861716933462897540610176857051835961045825584001173729068283010189430256071521796079382088815378459191710,
      79028125664251023267592902142824911578285092877783752922769597743751000758961739982991572166770680089008517517352241438601112370920166106736164608),
     (349752, 465,
      63750302624814271273344867758823311022670912751151426558116257356860926199192694392486906364133401212916987763284339881533606740718640564847588189,
      111888778757952169894620162446661944891630845849448632599963576470097942801579206345632338207916463960172639227837292408670455727547152605548019286)),
    ((994695, 465,
      160091773413048955884345126300431751122849401810815951871774779249488389645412701736952081994229580789529003736538831478511694246066219282216909783,
      348441449662561286119204351060991360367094356538699124888451389212260535526821169275608349961259086633498476865261383662062093328154629475543085084),
     (355695, 467,
      12881596385578226831813779520061517882783305821853063456088210007871785066683500750688454250294461078966843776909281481471777692351457946083361230,
      99255885045086114657960618679679679877073228945111917168258656958087200854698304410743744040744446290008134666698221811910092541267310153369979682))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 236 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_244_251 (i : ℕ) (hi : 244 ≤ i) (hi' : i ≤ 251)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((4018554, 465,
      419130273756796974334460899530567486834685249264615376893853216345733028499429239530932695940668941839018242450829062696101793627347319269552278236,
      509212507846543051803920856732421586360808929120176402710103768087062845889364641007549200925027806582374951834800232853205339660508319373350898591),
     (1473945, 467,
      902058958806662598631831078088767720813417786689688858280518567130525048462996920727811936179252175049052614554138928156384433222922564578134543875,
      1580635221410973834450621813444703222388597457269219344592879215636962671447603967862298861740490592101754601999982184884425801501698407790496685386)),
    ((961677, 469,
      2414945046340667406157285566110310813122068309702069176622719219333611220586686052847290585395011256161440272592863889338485949497094009790526899918,
      5079482444057037311707634430614702910857706675954612872447048142796162991267843989607300170871571101330583551310077964743292858984492837553401233058),
     (1413897, 469,
      3792719190928574423430313743134158589678398105507633366421768072939463412831397839444043474414747757524942727558722095397795506450661772688204172258,
      6806741739451631575671320180394282026111349392055410722881350070646647591743738266688597836759857513482167822702363494343441255161061470755761263398)),
    ((249090, 473,
      5345922992535030541614326061702591449347315800548973705938829672150806790747498723766602368491742705446694464766190140145785160467833076744456682735,
      18526846052190796466625519580041502595987771930170139294389759670893269745152957076965220183356319311783929185532207020570154940308617773907304812442),
     (370557, 473,
      7403319962554160092541663074786017601452020771814491376210363608282019302623880700615981247751413515781101336893584860451504711823227396454986725735,
      27581773115675175607442947693873647004351818873729238319299945727371634715259986145695462199827054877047812770587686185205224298408855674282851873539)),
    ((959079, 473,
      44297587443604735281451263418449336133916440438537171379924904037617841793279001949426247540459132095807347959800746555731616857657414389705126584342,
      25084112248566210198849797504101724592434793114582887873243822309005550423014398900842649534774221705341353706490590195033155303673443189221007296486),
     (359445, 475,
      61139545993357033200121252334671783959657779425244418872327585897564688142098337002374644202517210593020721893810504282198934771969230186213257493432,
      136223741151594189974609890096128654647613641605284104696523871904868632379612099109906197957602985683160478169047695432006265861259054486642230174388)),
    ((3964077, 473,
      141522635547375164047903318081511732544948944854415744186829708830768223156792892211785229413866803762763336580316444688367251095491242098670154379371,
      137200990337416931483315685226333044825488901338514111275224958651437449358365568665128750623448158505280569616183576340185674476986856425662410797588),
     (1484010, 475,
      5356620470361345764842735947569812406314832126414952879152720463337923796512157467987359865506380005640819109603554727516474949064652818951613232801,
      433049149406640573218984733217702677588702753969753045699318415956417836196982630807496773414297134847346781420428459923228661107001545427751970591402)),
    ((261660, 479,
      679336595606822787082983994761449640372273016546581431969025182491478809319631075703147732488226519702205595462794863273468273487978546014525196620056,
      525574640711186486596816906515065186473488561380432500690381686981465601901848206960916580156020025983723044147286790977249788681505786665246612219552),
     (364053, 479,
      687312811079384864752341530873419246002230530398180862934858329857706698326516698286256210450191002439696541185953816519483970734506214067231015144351,
      673293690070532613139978880739075195210881160292848736150792127955606218993069294685808426019943885172810448124699550635794596421256047360670012770340)),
    ((955035, 479,
      1353066209274818559998008678296996486225453617648905559330179616346142069310568572146370137913036664006514818680436783252777293414559104993997536409389,
      4209984131123075402893474740567724964942816058197540599287410471992922803255283185163278444165372080828731923258380232789098628705413595971741608705677),
     (357969, 481,
      957578204212430751892663182230592326063306619040475317114979989504080296262344351952163712076865623308710054464652528513457251064673904161355539625069,
      2544052821291716633440341753969250219228131796068128472971960680205939184977609544233431017717030753903545811965025333766247506429891094398603665015239)),
    ((1029834, 481,
      3623830591122540131999420472043140722820363890871010992759189814107866398019278364844610087608755812933001800737728633181669340526547071206167396381389,
      5101843062537500996551627429770444300599930304766153362606779337813352704962371507542860280380075890644103045701925166693212137418622251336861734026664),
     (381555, 483,
      14940096270739620607098003100109791840078972417792511544343310915450076792176647695868019386908196535041790238082410170909917991442021418091352659765066,
      2744631320927071831419757336582400237255627338654598760942930835141731203334678093734495333636249445952608774834681595178423236615884461841380924609516))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 244 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_252_256 (i : ℕ) (hi : 252 ≤ i) (hi' : i ≤ 256)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1018815, 483,
      47578873746339568220704682357993887545695771034185311864728806440425825904220249371520982122176200435601950755946783374218383453248737830104879045227264,
      95911468750100442871228830471566154339830234079277424777973628579803854085102864352410465393632890936268683038796830248467855314213392153034483697168653),
     (1432491, 483,
      5725516832530475207219247391561751307044186195006314281314565025188729751552503027526973808791792052059702892705297820452929766415545874493395305363658,
      53584303304238432678194186098922333462884160810130876400103968999000444293052956818426447392796938669087852255366430488808194326583629996994547886413978)),
    ((1011234, 485,
      33935244190319093031367227026084143913576631531036279042569711027225354152822746968008768014997734871297519382083329092834686023454687410211060354927592,
      207576333769822150514960012296436358642885767958214847574286298324487555097871180960893362174531616652448702407607099836790487763980865423371027568225229),
     (372723, 487,
      115510062532762568617713776755829346512199059038790573847641712320295363657360140607945631108813112410080151141369579517644020443414730507456039407555887,
      448964977849493998229277804890163860033421696946004706543071599538137278165227412002126460562033637529755385904561458803344570535899801288100003842927048)),
    ((4059519, 485,
      77184583015032837563111425006779450114483767888684089269868725282728545868003437171595467053670607964287759866499675308939748765653974615456581280859525,
      1250049530009001095149610295276980783853968008712693103196123751993571592869588048120757507212055875464829620102209470917965560750710705666838847349517321),
     (1489965, 487,
      524065523349044645647505888214011036341579597334650583894773800953008705219622075307564710836991966355848818364805270336495849910204356535381728924246889,
      1349308338124537450001037717600863914979985773611510190872094817659282876057628512554394972953187329622639303740229567523892049126402702223473705540930846)),
    ((1025115, 489,
      2603797152428769877615186634349186185391208937227000925905638209093070808455131399701793631753435377951498451379070529139061400707363736190792683739910481,
      3091521872917168548383955878363300360533003923841516956872812079649062744188257197263127203684530085040048142748123635565323106147614817087873810075803097),
     (5652105, 487,
      1356579617208298915342980686829781579732531049055710035585931545478600544912715078494945375924763590974678544641701217894413575644625277749749784328510487,
      2348186388764172089608434877196628102931905596986000225638225657358747395344652578431037585832836795451840702321009590264560585431843514117228779745938573)),
    ((3762927, 489,
      3776183889572415972069264717387935700577100889729605096273399705660872354441766045165655573538131162332564104862938093597244687333489411707300988198727286,
      19577657558875111651391032716791018503380860778402654058134410429412153765724337726181855145088774405490102503128097550061894209692895824537152533090621381),
     (1407855, 491,
      16474678515758378839481954760825527436819020876793163445910165474264549662340870457508502045221708951239329381268958612200687100952475666540456799612864012,
      5049812885598679809751080591094554160213335621435279858853295302554121131922326889215440904927164034310978194656748555525322506102623385472347539860530253))]
  have len : rows.length = 5 := rfl
  exact verifyBlock_sound 252 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


private theorem all_windows (i : ℕ) (hi : 4 ≤ i) (hi' : i ≤ 256)
    (B : ℕ) (hB : 2*(1 <<< (2*i))+1 ≤ B) (hB' : B < 4*(1 <<< (2*i))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  by_cases h : i ≤ 11
  · interval_cases i
    · exact window_8 B hB hB'
    · exact window_10 B hB hB'
    · exact window_12 B hB hB'
    · exact window_14 B hB hB'
    · exact window_16 B hB hB'
    · exact window_18 B hB hB'
    · exact window_20 B hB hB'
    · exact window_22 B hB hB'
  by_cases k : i ≤ 19
  · exact windows_12_19 i (by omega) k B hB hB'
  by_cases k : i ≤ 27
  · exact windows_20_27 i (by omega) k B hB hB'
  by_cases k : i ≤ 35
  · exact windows_28_35 i (by omega) k B hB hB'
  by_cases k : i ≤ 43
  · exact windows_36_43 i (by omega) k B hB hB'
  by_cases k : i ≤ 51
  · exact windows_44_51 i (by omega) k B hB hB'
  by_cases k : i ≤ 59
  · exact windows_52_59 i (by omega) k B hB hB'
  by_cases k : i ≤ 67
  · exact windows_60_67 i (by omega) k B hB hB'
  by_cases k : i ≤ 75
  · exact windows_68_75 i (by omega) k B hB hB'
  by_cases k : i ≤ 83
  · exact windows_76_83 i (by omega) k B hB hB'
  by_cases k : i ≤ 91
  · exact windows_84_91 i (by omega) k B hB hB'
  by_cases k : i ≤ 99
  · exact windows_92_99 i (by omega) k B hB hB'
  by_cases k : i ≤ 107
  · exact windows_100_107 i (by omega) k B hB hB'
  by_cases k : i ≤ 115
  · exact windows_108_115 i (by omega) k B hB hB'
  by_cases k : i ≤ 123
  · exact windows_116_123 i (by omega) k B hB hB'
  by_cases k : i ≤ 131
  · exact windows_124_131 i (by omega) k B hB hB'
  by_cases k : i ≤ 139
  · exact windows_132_139 i (by omega) k B hB hB'
  by_cases k : i ≤ 147
  · exact windows_140_147 i (by omega) k B hB hB'
  by_cases k : i ≤ 155
  · exact windows_148_155 i (by omega) k B hB hB'
  by_cases k : i ≤ 163
  · exact windows_156_163 i (by omega) k B hB hB'
  by_cases k : i ≤ 171
  · exact windows_164_171 i (by omega) k B hB hB'
  by_cases k : i ≤ 179
  · exact windows_172_179 i (by omega) k B hB hB'
  by_cases k : i ≤ 187
  · exact windows_180_187 i (by omega) k B hB hB'
  by_cases k : i ≤ 195
  · exact windows_188_195 i (by omega) k B hB hB'
  by_cases k : i ≤ 203
  · exact windows_196_203 i (by omega) k B hB hB'
  by_cases k : i ≤ 211
  · exact windows_204_211 i (by omega) k B hB hB'
  by_cases k : i ≤ 219
  · exact windows_212_219 i (by omega) k B hB hB'
  by_cases k : i ≤ 227
  · exact windows_220_227 i (by omega) k B hB hB'
  by_cases k : i ≤ 235
  · exact windows_228_235 i (by omega) k B hB hB'
  by_cases k : i ≤ 243
  · exact windows_236_243 i (by omega) k B hB hB'
  by_cases k : i ≤ 251
  · exact windows_244_251 i (by omega) k B hB hB'
  exact windows_252_256 i (by omega) hi' B hB hB'


/-- Largest denominator at most three times the dyadic scale. -/
def H1 : Prop :=
  ∀ e B : ℕ, 512 < e → Even e → B ≤ 3*2^e →
  let q := 2^e
  2*q+1 ≤ B → B < 4*q →
  ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
  (∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
    ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
  ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d) →
  2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R →
  (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
  let L := R.lcm id
  (∑ d ∈ R, L/d) ≠ L

/-- Largest denominator above three times the dyadic scale. -/
def H2 : Prop :=
  ∀ e B : ℕ, 512 < e → Even e → 3*2^e < B →
  let q := 2^e
  2*q+1 ≤ B → B < 4*q →
  ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
  (∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
    ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
  ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d) →
  2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R →
  (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
  let L := R.lcm id
  (∑ d ∈ R, L/d) ≠ L

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1.H1 := by
  intro lower upper e he heven
  dsimp only
  intro hminus hplus R hb hm hp gap hs
  let q : ℕ := 2^e
  obtain ⟨B, hBR, hmax⟩ := Finset.exists_max_image R id ⟨_,hp⟩
  obtain ⟨A, hAR, hmin⟩ := Finset.exists_min_image R id ⟨_,hp⟩
  have hpos : ∀ d ∈ R, 0 < d := fun d hd => by have := (hb d hd).1; omega
  have hAB : 2*A ≤ B+1 := minimum_bound R hmin hmax hpos hs
  have hB : 2*q+1 ≤ B := hmax _ hp
  have hB' : B < 4*q := (hb B hBR).2.1
  have takes_pair (hw : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p) : False := by
    obtain ⟨p, ⟨hbig, hpp, hpr⟩, hlow, hhigh⟩ := hw
    exact pair_obstruction R hAR hBR hmax hpos hAB hbig hlow hhigh hpp hpr gap hs
  obtain ⟨i, hi⟩ := heven
  have hindex : e = 2*i := by omega
  by_cases hsmall : e ≤ 512
  · by_cases he' : e < 8
    · have hh : e = 2 ∨ e = 4 ∨ e = 6 := by omega
      rcases hh with rfl | rfl | rfl <;> exact hminus (by norm_num)
    · apply takes_pair
      have h := all_windows i (by omega) (by omega) B
      simp only [Nat.shiftLeft_eq, one_mul, ← hindex] at h
      exact h hB hB'
  · by_cases hw : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p
    · exact takes_pair hw
    have hno : ∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
        ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime := by
      intro p h3 h2 hB hp
      exact ⟨fun h => hw ⟨p, ⟨h3,hp,Or.inl h⟩,h2,hB⟩,
        fun h => hw ⟨p, ⟨h3,hp,Or.inr h⟩,h2,hB⟩⟩
    have hbounds : ∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d :=
      fun d hd => ⟨(hb d hd).1,hmax d hd,(hb d hd).2.2⟩
    have hEven : Even e := ⟨i,hi⟩
    have heq := natural_sum_eq R hpos hs
    by_cases hcut : B ≤ 3*q
    · exact lower e B (by omega) hEven hcut hB hB' hminus hplus hno R hbounds hm hp hBR gap heq
    · exact upper e B (by omega) hEven (by omega) hB hB' hminus hplus hno R hbounds hm hp hBR gap heq


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H1_R1
