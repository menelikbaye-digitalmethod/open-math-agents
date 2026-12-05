import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H2_R1

/-!
The largest denominator B lies strictly between 3q and 4q. A prime p above q
with 2p < B < 3p cannot occur, and 2p would be the sole multiple of p.
A prime adjacent to 2p also cannot occur, contradicting the gap bound.

The resulting good-prime windows cover every B in the upper dyadic range
through exponent 512. For exponent 5 the certificates at p = 41 and p = 53
cover overlapping ranges. Above 512 the remaining even and odd cases are
written as natural-number equations after clearing denominators.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1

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

private theorem obstruction {q p B : ℕ} (hq : 2 ≤ q) (hbig : 3 < p)
    (hqp : q < p) (h2pB : 2*p < B) (hBp3 : B < 3*p) (hB3q : 3*q < B)
    (hp : p.Prime) (hr : (2*p - 1).Prime ∨ (2*p + 1).Prime)
    (R : Finset ℕ) (hR : ∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬ q ∣ d)
    (hBR : B ∈ R) (hmax : ∀ d ∈ R, d ≤ B)
    (hsmall : ∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d)
    (hdense : ∀ a ∈ insert q (insert (3*q) R), ∀ b ∈ insert q (insert (3*q) R),
      ∀ x, a ≤ x → x < b → x ∈ insert q (insert (3*q) R) ∨
        x+1 ∈ insert q (insert (3*q) R)) :
    ∑ d ∈ R, 1 / (d : ℝ) ≠ 1 - 4 / (3*(q : ℝ)) := by
  intro hs
  let T := insert q (insert (3*q) R)
  have hqR : q ∉ R := fun h => (hR q h).2.2 (dvd_refl _)
  have h3R : 3*q ∉ R := fun h => (hR _ h).2.2 (dvd_mul_left _ _)
  have hq3 : q ≠ 3*q := by omega
  have hleft : q ∈ T := mem_insert_self _ _
  have hright : B ∈ T := mem_insert_of_mem (mem_insert_of_mem hBR)
  have hT : ∀ d ∈ T, 0 < d ∧ d ≤ B := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · omega
    rcases mem_insert.mp hd with rfl | hd
    · omega
    exact ⟨(hR d hd).1.trans_lt' (by decide), hmax d hd⟩
  have hsum : ∑ d ∈ T, 1 / (d : ℝ) = 1 := by
    have hqT : q ∉ insert (3*q) R := by simp [hq3, hqR]
    rw [Finset.sum_insert hqT, Finset.sum_insert h3R, hs, Nat.cast_mul]
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have prime_missing (r : ℕ) (hrp : r.Prime) (hrq : q < r) (hr3 : 3 < r)
      (hbound : B < 3*r) : r ∉ T := by
    intro h
    rcases mem_insert.mp h with he | h
    · omega
    rcases mem_insert.mp h with he | h
    · rw [he] at hrp
      obtain hh | hh := (Nat.dvd_prime hrp).mp (dvd_mul_right 3 q)
      · omega
      · omega
    obtain ⟨d, hd, hpdiv⟩ := hsmall r h hrp hr3
    exact (not_le_of_gt hbound) (hpdiv.trans (hmax d hd))
  have hpT : p ∉ T := prime_missing p hp hqp hbig hBp3
  have h2pT : 2*p ∉ T := by
    intro h
    apply prime_cannot_be_unique hp h (dvd_mul_left _ _) (fun d hd => (hT d hd).1) ?_ hsum
    intro d hd hne hdiv
    obtain ⟨k, rfl⟩ := hdiv
    obtain ⟨hpos, hle⟩ := hT (p*k) hd
    have hk : k < 3 := by
      by_contra! hk
      have : 3*p ≤ p*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hk
      omega
    interval_cases k
    · simp at hpos
    · exact hpT (by simpa using hd)
    · exact hne (by omega)
  rcases hr with hr | hr
  · have hm := prime_missing (2*p-1) hr (by omega) (by omega) (by omega)
    rcases hdense q hleft B hright (2*p-1) (by omega) (by omega) with hh | hh
    · exact hm hh
    · rw [show 2*p-1+1=2*p by omega] at hh
      exact h2pT hh
  · have hm := prime_missing (2*p+1) hr (by omega) (by omega) (by omega)
    exact (hdense q hleft B hright (2*p) (by omega) h2pB).elim h2pT hm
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


private theorem proth_pair (e k s a b : ℕ) :
    let q := 1 <<< e
    let scale := 1 <<< (s+1)
    let p := k*scale+1
    let r := 2*p-1
    (decide (0 < k ∧ k < scale ∧ 3 < p ∧ q < p ∧ 2*p < 3*q ∧ 4*q ≤ 3*p) &&
      (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
      (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)) = true →
    ∃ p : ℕ, 3 < p ∧ q < p ∧ 2*p < 3*q ∧ 4*q ≤ 3*p ∧ p.Prime ∧
      ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  dsimp only
  let q := 1 <<< e
  let scale := 1 <<< (s+1)
  let p := k*scale+1
  let r := 2*p-1
  change (_ && (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
      (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)) = true → _
  intro h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk, hk2, hbig, hlo, hhi, htop⟩, hpa⟩, hpb⟩ := h
  have hscale2 : 1 <<< ((s+1)+1) = 2 * scale := by
    simp [scale, Nat.shiftLeft_eq, pow_succ, mul_comm]
  have scale_pos : 0 < scale := by simp [scale, Nat.shiftLeft_eq]
  refine ⟨p, hbig, hlo, hhi, htop, ?_, Or.inl ?_⟩
  · exact prime_from_squares hk hk2 rfl hpa
  · apply prime_from_squares (s := s+1) (k := k) hk
    · rw [hscale2]
      omega
    · rw [hscale2]
      dsimp only [p]
      rw [Nat.mul_add]
      have h : 2 * (k*scale) = k * (2*scale) := by ring
      omega
    · exact hpb

private theorem proth_block (first : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ)) :
    ((rows.zipIdx first).all fun (⟨k,s,a,b⟩, e) =>
      let q := 1 <<< e
      let scale := 1 <<< (s+1)
      let p := k*scale+1
      let r := 2*p-1
      decide (0 < k ∧ k < scale ∧ 3 < p ∧ q < p ∧ 2*p < 3*q ∧ 4*q ≤ 3*p) &&
        (Nat.rec (a % p) (fun _ x => x^2 % p) s == p-1) &&
        (Nat.rec (b % r) (fun _ x => x^2 % r) (s+1) == r-1)) = true →
    ∀ e, first ≤ e → e < first + rows.length →
      ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < 3*(1 <<< e) ∧
        4*(1 <<< e) ≤ 3*p ∧ p.Prime ∧
        ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  intro h e hlo hhi
  have hi : e-first < rows.length := by omega
  let row := rows[e-first]
  have hidx : (row, first + (e-first)) ∈ rows.zipIdx first := by
    rw [List.mk_add_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hi
  rw [Nat.add_sub_of_le hlo] at hidx
  have hc := List.all_eq_true.mp h _ hidx
  exact proth_pair e row.1 row.2.1 row.2.2.1 row.2.2.2 hc
set_option maxRecDepth 4096 in
private theorem window_3 (B : ℕ) (hlo : 3*(1 <<< 3) < B) (hhi : B < 4*(1 <<< 3)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 3) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨11, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_4 (B : ℕ) (hlo : 3*(1 <<< 4) < B) (hhi : B < 4*(1 <<< 4)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 4) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨23, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_5 (B : ℕ) (hlo : 3*(1 <<< 5) < B) (hhi : B < 4*(1 <<< 5)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 5) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  by_cases hb : B ≤ 122
  · exact ⟨41, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩
  · exact ⟨53, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_6 (B : ℕ) (hlo : 3*(1 <<< 6) < B) (hhi : B < 4*(1 <<< 6)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 6) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨89, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_7 (B : ℕ) (hlo : 3*(1 <<< 7) < B) (hhi : B < 4*(1 <<< 7)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 7) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨173, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_8 (B : ℕ) (hlo : 3*(1 <<< 8) < B) (hhi : B < 4*(1 <<< 8)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 8) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨359, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_9 (B : ℕ) (hlo : 3*(1 <<< 9) < B) (hhi : B < 4*(1 <<< 9)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 9) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨683, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_10 (B : ℕ) (hlo : 3*(1 <<< 10) < B) (hhi : B < 4*(1 <<< 10)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 10) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨1399, by decide, by decide, by omega, by omega,
      by norm_num, Or.inl (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_11 (B : ℕ) (hlo : 3*(1 <<< 11) < B) (hhi : B < 4*(1 <<< 11)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 11) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨2741, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_12 (B : ℕ) (hlo : 3*(1 <<< 12) < B) (hhi : B < 4*(1 <<< 12)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 12) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨5479, by decide, by decide, by omega, by omega,
      by norm_num, Or.inl (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_13 (B : ℕ) (hlo : 3*(1 <<< 13) < B) (hhi : B < 4*(1 <<< 13)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 13) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨11047, by decide, by decide, by omega, by omega,
      by norm_num, Or.inl (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_14 (B : ℕ) (hlo : 3*(1 <<< 14) < B) (hhi : B < 4*(1 <<< 14)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 14) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨21859, by decide, by decide, by omega, by omega,
      by norm_num, Or.inl (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_15 (B : ℕ) (hlo : 3*(1 <<< 15) < B) (hhi : B < 4*(1 <<< 15)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 15) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨43691, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_16 (B : ℕ) (hlo : 3*(1 <<< 16) < B) (hhi : B < 4*(1 <<< 16)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 16) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨87383, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_17 (B : ℕ) (hlo : 3*(1 <<< 17) < B) (hhi : B < 4*(1 <<< 17)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 17) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨174859, by decide, by decide, by omega, by omega,
      by norm_num, Or.inl (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_18 (B : ℕ) (hlo : 3*(1 <<< 18) < B) (hhi : B < 4*(1 <<< 18)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 18) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨349529, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

set_option maxRecDepth 4096 in
private theorem window_22 (B : ℕ) (hlo : 3*(1 <<< 22) < B) (hhi : B < 4*(1 <<< 22)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< 22) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  norm_num [Nat.shiftLeft_eq] at hlo hhi
  exact ⟨5592869, by decide, by decide, by omega, by omega,
      by norm_num, Or.inr (by norm_num)⟩

private theorem windows_3_18 (e : ℕ)
    (hel : 3 ≤ e) (heh : e ≤ 18) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  interval_cases e
  · exact window_3 B hlo hhi
  · exact window_4 B hlo hhi
  · exact window_5 B hlo hhi
  · exact window_6 B hlo hhi
  · exact window_7 B hlo hhi
  · exact window_8 B hlo hhi
  · exact window_9 B hlo hhi
  · exact window_10 B hlo hhi
  · exact window_11 B hlo hhi
  · exact window_12 B hlo hhi
  · exact window_13 B hlo hhi
  · exact window_14 B hlo hhi
  · exact window_15 B hlo hhi
  · exact window_16 B hlo hhi
  · exact window_17 B hlo hhi
  · exact window_18 B hlo hhi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_19_21 (e : ℕ)
    (hel : 19 ≤ e) (heh : e ≤ 21) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (729, 9,
      371573,
      954501),
    (351, 11,
      672384,
      2707230),
    (375, 12,
      440820,
      1138934)]
  have len : rows.length = 3 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 19 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

private theorem windows_22_22 (e : ℕ)
    (hel : 22 ≤ e) (heh : e ≤ 22) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  interval_cases e
  · exact window_22 B hlo hhi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_23_38 (e : ℕ)
    (hel : 23 ≤ e) (heh : e ≤ 38) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (1413, 12,
      7849852,
      11251663),
    (375, 15,
      16835282,
      25331181),
    (1401, 14,
      5236368,
      56499279),
    (1401, 15,
      56499279,
      133993706),
    (2871, 15,
      175405730,
      99464975),
    (45, 22,
      48510621,
      739831874),
    (375, 20,
      228383098,
      682289494),
    (1533, 19,
      46664241,
      558633070),
    (5625, 18,
      771229592,
      3914662928),
    (5481, 19,
      4267580946,
      5644156971),
    (3045, 21,
      12569686217,
      5485000738),
    (357, 25,
      16556787184,
      28076706141),
    (717, 25,
      47608259652,
      46064538611),
    (2769, 24,
      90721762913,
      52410799978),
    (22221, 22,
      50275241713,
      54444002135),
    (21933, 23,
      249017785222,
      551286230907)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 23 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_39_54 (e : ℕ)
    (hel : 39 ≤ e) (heh : e ≤ 54) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (22173, 24,
      31235730521,
      1128783644927),
    (22032, 25,
      1454635527957,
      273915307261),
    (22257, 26,
      1551904213208,
      4989925650571),
    (21966, 27,
      125336216012,
      7056299304006),
    (22563, 28,
      4899415910738,
      5869211163848),
    (22002, 29,
      6334284180539,
      15297267911314),
    (21882, 30,
      13131145010480,
      2093721673198),
    (22050, 31,
      86205074408507,
      86531738193646),
    (21879, 32,
      34915994262762,
      56153181554330),
    (21897, 33,
      95609782108851,
      220744320916348),
    (22032, 34,
      213618231338475,
      1395177008210116),
    (22566, 35,
      992049651344465,
      435053128483589),
    (21900, 36,
      2342768544297378,
      1372466319671682),
    (22239, 37,
      1975345843531355,
      6494904736646948),
    (21981, 38,
      8715654664023763,
      10372670652529170),
    (22668, 39,
      24119459148200143,
      19476165251961824)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 39 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_55_70 (e : ℕ)
    (hel : 55 ≤ e) (heh : e ≤ 70) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (22458, 40,
      47286131070771065,
      31650810384607687),
    (24249, 41,
      81208621209413613,
      79097104965133459),
    (23991, 42,
      8885544366122402,
      340836475499964663),
    (22641, 43,
      218257524147819425,
      626543113711277327),
    (22173, 44,
      106577618644040258,
      330978591425210358),
    (22947, 45,
      659877904531303137,
      1695121829012727791),
    (22257, 46,
      65158016917946208,
      2270174529729784188),
    (22311, 47,
      3006587001018733868,
      10028932019096196782),
    (22029, 48,
      8527952542917127414,
      13273001229537344316),
    (23664, 49,
      9704214607649185354,
      18499889531703756723),
    (21891, 50,
      20952892870504466447,
      82701992802182740020),
    (22941, 51,
      48612640892714460806,
      26393314980073808622),
    (22953, 52,
      200237362714500985572,
      276600768905589012987),
    (22197, 53,
      115013556389367834903,
      46639521593892341498),
    (22845, 54,
      374362383097723982419,
      1247149598568511267869),
    (23115, 55,
      319184141655652312712,
      9530304960667824453)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 55 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_71_86 (e : ℕ)
    (hel : 71 ≤ e) (heh : e ≤ 86) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (21903, 56,
      1756189486978285365242,
      2756474817340781417141),
    (23199, 57,
      1698557953092585615447,
      10670577418047834586479),
    (22620, 58,
      7750352712083641936866,
      7616483342177621430780),
    (24273, 59,
      23073572084029796753818,
      25224702456927947633516),
    (22953, 60,
      34473134955954070778234,
      29565106234896569946965),
    (24174, 61,
      1550791373917919557342,
      221705011738956387559176),
    (21921, 62,
      103347227756387569041488,
      24223914610362287457764),
    (22548, 63,
      143397673565660820182691,
      71651101801733778014398),
    (22719, 64,
      553180328950455775042986,
      1611541938839474771144646),
    (22239, 65,
      713628343600115029663601,
      2117234860702840960799548),
    (22365, 66,
      1703419885659141047009805,
      4799820753297909217633826),
    (22275, 67,
      869784142942863209768318,
      1484762875044957546351679),
    (22965, 68,
      11898447879731629091033115,
      11838752418659675210639013),
    (22425, 69,
      26012944290264745446339563,
      46050891229813443505772100),
    (21885, 70,
      42294729898777744179819242,
      96069617573204283693091076),
    (22365, 71,
      27389782235696555436758332,
      198105590961331103471903491)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 71 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_87_102 (e : ℕ)
    (hel : 87 ≤ e) (heh : e ≤ 102) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (23088, 72,
      60356174463889165779398016,
      249915051848466737684749499),
    (349677, 69,
      396884092430451358058646618,
      505600846931525993339252206),
    (23286, 74,
      298154984083543342206269301,
      743757736749707266111846720),
    (352170, 71,
      541296073769462642027155887,
      2941297109896518258535167873),
    (350520, 72,
      680986009942385238722342956,
      4173173253066770084361112561),
    (350520, 73,
      4173173253066770084361112561,
      13059081436440000254707864625),
    (353316, 74,
      9140537920424497916484503986,
      21509606035975372774206443138),
    (22143, 79,
      14150251512140657117011850295,
      20411255441293938843395598217),
    (22059, 80,
      52560077405676036522599020475,
      12460028050948210223606729334),
    (22497, 81,
      29713653044728492507152280083,
      161483884995466032716004161902),
    (21996, 82,
      168028077711998017430136597099,
      264533427991652162161758963771),
    (349938, 79,
      68428504742586003091821227021,
      5985928961286223435094568789),
    (21954, 84,
      323770858227361833044032938175,
      862869832970435109268856463753),
    (23055, 85,
      1032843465910940763199041404977,
      204550556321013665578329096480),
    (24180, 86,
      2479702322274075777323150732899,
      2284533467615364248180138343658),
    (22170, 87,
      5471112668432053728650342917562,
      3167949953546431094389362319014)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 87 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_103_118 (e : ℕ)
    (hel : 103 ≤ e) (heh : e ≤ 118) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (350193, 84,
      7821497269089126002849340301519,
      7576605943397834835242257536507),
    (22254, 89,
      4703431238543860359158609414154,
      17116806466823142379382942214353),
    (24357, 90,
      51411869113171179675842593273838,
      98248754543627940933480031937088),
    (24573, 91,
      51991755597349699358085464942105,
      176345002499249818283389344746975),
    (23259, 92,
      141167557653560657884784678456475,
      196700107165225565384820474877001),
    (23907, 93,
      38796008575209849369499186939050,
      552161476053412904935687376599184),
    (21876, 94,
      463508301690528025612729831100170,
      681325134826895168884282558389980),
    (23286, 95,
      1329819536619044373141944683893103,
      2721540782636691907454529125663777),
    (23823, 96,
      3678217834161124445728642608333592,
      6719019657301464714471174324231008),
    (359787, 93,
      6992637257931631189214143668843589,
      13213016027677041105984289610627700),
    (352746, 94,
      2502596448581489154403007848045488,
      23109789681415268287484628687790113),
    (24240, 99,
      8382292230031376139124044543042779,
      38135167016775054264093486390250931),
    (22740, 100,
      14939701923756616296106052454541673,
      76939294791112855108777549332982430),
    (21924, 101,
      32335452849872646317654181213384812,
      50190870147832842667701198177943358),
    (22560, 102,
      191729941445479113589707559424096695,
      309066463914164623830356966074771558),
    (349848, 99,
      221510441630409476826110443207623504,
      77473744314731314441329026533452157)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 103 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_119_134 (e : ℕ)
    (hel : 119 ≤ e) (heh : e ≤ 134) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (354099, 100,
      883486332146493409274017104502652323,
      1722284168984953852913026994140958917),
    (22632, 105,
      1316331986080136479497028974287424238,
      1535110061675462195959573799350312348),
    (22296, 106,
      3033545605110250621630805779212360558,
      2173402267295697528162507033185296463),
    (350436, 103,
      6775491495011644836891751141661152693,
      982636407543435104183176868048384367),
    (23409, 108,
      10997339351800693755079354590706911455,
      2686509361191209237584801683892437508),
    (352767, 105,
      1935895094583899234864333297815528569,
      43767651470645871217810134123851833070),
    (22461, 110,
      28030106094426806115132844289791587575,
      105356330433228305701597365027451496658),
    (357981, 107,
      41408581064553047087355467474464404707,
      176377175578257556866734591774778261847),
    (349929, 108,
      91802196238034646205528723277461428545,
      299926377813664955948231158670604813162),
    (22437, 113,
      319477301030055940487412028570840490479,
      426062623442817979330782575990334087038),
    (24402, 114,
      156493458474485844696932633894638188196,
      385980740618867124084859712308284881152),
    (23058, 115,
      1307999020119385387571938741004704473348,
      40390975287433866482256863837394952970),
    (24078, 116,
      1888985438825515651388944062963839898822,
      112071311229414703284286295560855334079),
    (23022, 117,
      463778700412301289277007794056967804460,
      2773223209884802815051035950796153309573),
    (22611, 118,
      9362435822975869141622089891959586796669,
      20216155410714631761215821732005499379742),
    (349863, 115,
      2831351829295732703735294777120637364584,
      2566955557100207431209542901785256127625)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 119 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_135_150 (e : ℕ)
    (hel : 135 ≤ e) (heh : e ≤ 150) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (358503, 116,
      10522158612210418430140428044221533129439,
      103659391948776670211408800933471805831400),
    (22029, 121,
      80483927836584830984718729535695678218214,
      99653040242881811215317086148724871485150),
    (350430, 118,
      34892945597806069464107339544629867045523,
      215407731267704866855775556057642279004335),
    (24315, 123,
      481239057594284593200914005364950577931736,
      743687440244677501562603584785136939397976),
    (349539, 120,
      411869906518841343109163752503454230484118,
      631091746394397893474301992191576409895487),
    (22449, 125,
      269783333901741190357493174289834507950850,
      3325372589974542732848031615865000844753457),
    (350340, 122,
      2698555995271073517224152481807267386314078,
      4573048127293498128617937243144725655174849),
    (24243, 127,
      4199999573609119324307139960436701664489381,
      7165758950546377094014018715982064481071472),
    (351375, 124,
      9567359246189562627734983980880032530330464,
      10372016450424290133072252173185899977073912),
    (22635, 129,
      27425600535872837964903392987595438342627558,
      51222739464626768820836918205792374784260801),
    (360222, 126,
      12322595930428138685134540630616007503409597,
      5207161606003395939821987714398865115722231),
    (22566, 131,
      18954687441604787643427512157096141261889226,
      105328685559525362203512719832269734688373682),
    (352203, 128,
      57131722874976008620103022037977536031932123,
      129962640782006494043854238968670995987054673),
    (351294, 129,
      5229586341444194690458913652181983638204642,
      916899414434529041127438569828312583850045373),
    (351912, 130,
      858236501005702781579573893735734370094541253,
      1177576418109557887009877780418499567355824981),
    (353850, 131,
      1858681486607890541183827384133840333398947300,
      336257475616419222394353492871720790680302969)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 135 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_151_166 (e : ℕ)
    (hel : 151 ≤ e) (heh : e ≤ 166) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (350874, 132,
      2471064832305843740811028818495290363650487547,
      3655653428547338754843775653662446997198402516),
    (352194, 133,
      2272718014289997412213547161265191411589003879,
      5669594253754778438015356001768998884825248396),
    (21930, 138,
      3565233813668104029511873259049930422760869711,
      9387857116407739440044870761224425556932371738),
    (349815, 135,
      6027831965506337318614617723887971414152056060,
      21431627124043129338684206134676094859964295803),
    (22974, 140,
      15671388716699275589192274134109415919803800216,
      36751879154894804554868976764058620814509621899),
    (349689, 137,
      4304599438387794734114779582186961127863165787,
      125591684101463680420182128741336660436661102389),
    (350571, 138,
      96429620121153404955148790815403856173604236026,
      392171053882163569532537100438012052690413227118),
    (352818, 139,
      43507226713354134902618198919415224005606091798,
      928906987261358457699178200236898134903501159971),
    (352398, 140,
      436454950823252947799076971534556225537708221031,
      677173172726866800821595832686459758473784886254),
    (22305, 145,
      1303140174269537440204503363882804380013912086748,
      391303959341641872952711200198028061642981817477),
    (350091, 142,
      3525042155141865542266115130796175727223068568802,
      2077337066741161989410261818901756914621413913978),
    (350943, 143,
      767384523083183200867989661498203207154218346883,
      1169260007874089180040406635822205390930224167173),
    (353784, 144,
      1872347872297154354246153300355680526119343249294,
      21465614923871696850665241608429901996969617626492),
    (22275, 149,
      8013772622363568864974273795027921141040332480387,
      62522079575073936442599194425710428806237118019735),
    (22275, 150,
      62522079575073936442599194425710428806237118019735,
      109350884473714020486123028679354291313745614056453),
    (358491, 147,
      9671822409130420855486423343776096009887336252911,
      51072740483755590556497073800535966753331317320247)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 151 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_167_182 (e : ℕ)
    (hel : 167 ≤ e) (heh : e ≤ 182) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (351390, 148,
      39279934411494365640224908056074666147571747904445,
      489071169598557372728886996589258218709874604967860),
    (349605, 149,
      17343058541797299954026712517216202120421157894461,
      532312490801198654696033448372929579203242885004541),
    (24147, 154,
      559825684752534666641090346671925916272610408420391,
      1177884475269794579080252461224211100556038559901892),
    (355041, 151,
      1743606288608261747493176296589347910091743320120098,
      340577760225969697535221916771067114863328136191193),
    (22695, 156,
      1561913864639799597582705254424667418022210257148287,
      2046703902635414238715039473131948876911727467032589),
    (22299, 157,
      2750115719153909261674442672973437441541178649506789,
      704990820149126986769718331066330782942626237345357),
    (23346, 158,
      9608365014743967606174360132197526087924114846768859,
      15956435384814113468826088636193896764615229742984186),
    (364596, 155,
      10012926468072856966466411918122645024668037765335733,
      33559920932986895657424347930941870040946325049100612),
    (22200, 160,
      38048046695983331360272538750552399775802800488328767,
      103279272743075740819861356511892073022889659276264605),
    (23142, 161,
      585745038497623873223628829934282810186417182719741,
      228681052759165681416724947930007601450256811958544120),
    (353766, 158,
      194785270145524823032255289280588319488692445183270120,
      267377766783205270837826754884307239923594483029858815),
    (353766, 159,
      267377766783205270837826754884307239923594483029858815,
      804185694668732013100467288778176746057678861342633972),
    (351948, 160,
      583723740802723721264158084675658317840003959928063045,
      759363371410586689331891382468082143531449305629247548),
    (352377, 161,
      708276939637211414896884672577184580868970788165535956,
      223796636500112201183457787497995565421587460602229509),
    (353382, 162,
      1983514386624700475166628824436542041395805404708462309,
      5586642711547432722767794283805036923536828982595683841),
    (351123, 163,
      1437637750081905814920885290353238091531039820189774204,
      14728026571605007559884113996911610575118261220305745182)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 167 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_183_198 (e : ℕ)
    (hel : 183 ≤ e) (heh : e ≤ 198) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (350460, 164,
      10948750676369900952691375711528395665631600187708394844,
      10276906995713792781697730275107518640322535834505302435),
    (23262, 169,
      26016988637102337502692909869890634484903680978836291123,
      8067499860021528130121746043227442734945403664147871359),
    (21891, 170,
      18397781202368306180651892492929715548720776821477912462,
      27994882351077124435543111091694358686811239746149586808),
    (362310, 167,
      93684637847027601159824140047966148759249379522791670245,
      83152062580538642994309244762739103664562551658594358142),
    (356259, 168,
      188137270549585025625139323177219967707096792381357804778,
      233836381077826890496791800102951876294281274073235138403),
    (384084, 169,
      564906451333460679545498315134756488055909069611538568477,
      895507196442092298343961854296751307428895340364385986238),
    (355146, 170,
      932240870612099544536576243534638865260789920018936241803,
      137902319936610357721635209458212024044740664102710744326),
    (357540, 171,
      1227663064519932384557306857853104788458164806596797810610,
      3224273083089970206767030568011400144179665929308235354671),
    (351255, 172,
      650233215649612914512941599548346102573484488205041201513,
      5228024214375554890976081081441972611666838039883412915235),
    (351324, 173,
      3793589707591605297483678118889510481371320246146768494435,
      9033798078822823535187898444370705280924409615654688486153),
    (357090, 174,
      2580001299137022911868458314684592421686510199919678471784,
      1081785025597198566308963662975840367596435669254311829963),
    (355176, 175,
      32115744122247820443361136820872225727771736666086254008536,
      49312972125034904063561713380004561430945422773895972556077),
    (352599, 176,
      30571702424942723752929451338849309174436680549087077346603,
      81967757955442409185608621027337384378116652536175387337956),
    (354414, 177,
      97514668785094339563516570291237275138982994919962511217108,
      43907279115414681609141227756195902403035692029155529688001),
    (354636, 178,
      260352197400463362137128466269974250910333138775580230054711,
      51862144928226185798416081959237878033449942067549652375000),
    (352815, 179,
      363730407399134908281707697744238509106161358487872303035573,
      243634606623506545946922784325836266793374346925959122528459)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 183 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_199_214 (e : ℕ)
    (hel : 199 ≤ e) (heh : e ≤ 214) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (350403, 180,
      226441029332171531531261118289362742538560390929185277613553,
      1341382340958932501771238320119588499021109666384406678736492),
    (354855, 181,
      2142362627837595554379808197030995891776006599826149659358527,
      616097662307916098082156067846950337019141056147624929116623),
    (358887, 182,
      3419433720503879256737016132263003479412000127187800630500372,
      3230277880699458874447264671834706417309811526239513151863106),
    (372381, 183,
      6224459313359039763826430411627878811268463693706508226889003,
      10905716986794049761927187338219392323360233567436938919627368),
    (349743, 184,
      3282374891410934913508964753475608607813158557539460823542177,
      20670751526972011570167594726738496984396844959952319736165826),
    (356127, 185,
      30014238629900898063472545544269463866671780818664327650713626,
      36666890233990557723053129399454827413252235461166123279633172),
    (23367, 190,
      46425441238902155112092571399360073946437414566970312251232034,
      63883913283106041596176163501245850965995264082881949426082000),
    (23436, 191,
      50587883628009542958790767878181576601815378654694469441774679,
      142204403992079670320733275348970882387919249630846314286083450),
    (349713, 188,
      209727478759068806062165528908268049695502119289093821320341371,
      532214478005149977555432796079713324503059775422814452187206483),
    (363825, 189,
      218959352724170974115969250831863308601542888018658656838757466,
      180234759454040839625879102782004270763782862576559843058619383),
    (360642, 190,
      641735532802655180322586250824973017758677153409525728397491899,
      1706680199877822127853554294631761574639985524065006831025313435),
    (350025, 191,
      457886030938670123419599532386176023949200429317237012386339590,
      3268185595296202313827139510522959964611569007141388140907527134),
    (23853, 196,
      1866312055216816053861225808661838210954322265106552220484455947,
      6404663483545712704024978444272155384173039992563632540384486127),
    (357960, 193,
      4891433821697577654655193808190012120493963157354266662617275502,
      13991840974777133282044089598940837833621908694285425258662213651),
    (349857, 194,
      14878238240912913466897312620900004612834545718726790274968954348,
      30300583662554946629253796207404316967828527000618908454922827632),
    (23445, 199,
      22406925088332217699361703434247453429220898277386510104519257022,
      13024266270588812184885389840541900899910244361557073581730680486)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 199 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_215_230 (e : ℕ)
    (hel : 215 ≤ e) (heh : e ≤ 230) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (351978, 196,
      27991209219961987189282490429533422590072764134890093124401857015,
      6094358111396742471277579230991856078620623992960680941489350470),
    (364389, 197,
      59155260330047464666590468419791670069685604505482734795346517998,
      193728361310876563546009897042945060254504998122137217265909653674),
    (351021, 198,
      57893154480196285507541447869452027916106405643504798579124497592,
      313224345079834258495908674554463950057455619004766031462599012862),
    (362586, 199,
      95019436324956993968736171597537366013399566472616872923904419424,
      1005729436101982206324438059243720903305091511790757398105922658888),
    (349785, 200,
      372126268858026379612312194711467540207366123960616348201724488070,
      1049969696466549510341949094261451476523101390596947843135128704391),
    (22005, 205,
      257536266363894890538137776563873040605871334425811069036497286576,
      3743760957362079242977517330040596031557442258802451056666536808922),
    (21876, 206,
      4116551709587173991305593959847150715064023474185557216184616149147,
      8237393820551588499407289068780652965575559981800256410383098807390),
    (353301, 203,
      1587812819729826681410971165705257034243724403541326842398130012831,
      3925455141158506735693727970705038472915025646780625928736312094020),
    (352905, 204,
      4879874526046014139746379378919539950007674165955938039085123920558,
      10285951528491820965476388475666169006685034350927490307097095019238),
    (353685, 205,
      462564787101452533646284466176190513332794918611599543786930150358,
      50895618587392258363293736926305000054453715230867504409719516709301),
    (387165, 206,
      2579103963244135549972423162988324569613858057741142427186694169709,
      39710278738225910872638331844779073060915166945391340042563697589332),
    (350520, 207,
      74789589826948853537000698297394614680579459231549467482594331273156,
      43417085268451689033864334423265232664886735457811463864328382008919),
    (23130, 212,
      27588975199723816557034051354191801929080650094883954051044777774902,
      305150978121914401077553248174577812100934541208965879008705415253223),
    (23130, 213,
      305150978121914401077553248174577812100934541208965879008705415253223,
      470636535858581870440347230313982559358175500526786396241708536942163),
    (353157, 210,
      242504204080179729954995793718346772036507943164120341787542461753957,
      2278539951524826718121533653496529262275903764300723556416681048985805),
    (22845, 215,
      1779954773505853237196116885067066535730978964839579729336750994840089,
      913769518031929784430170373259224653434595319615629926838192573257929)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 215 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_231_246 (e : ℕ)
    (hel : 231 ≤ e) (heh : e ≤ 246) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (351780, 212,
      869538800488291756491152440103675535549571773886792221177675956284546,
      5054039018485014036767552111205092084690518661202763506152691537398594),
    (364350, 213,
      2994175184701724737015622681831020321319246580584200983222911094694194,
      11986666150700741799221486027651675123959368400213133961212382177730139),
    (23952, 218,
      14980676113050054471731218966510373278911237546535786658574490821069899,
      13757273848373031147305713602628828283428678169742615213489378975014966),
    (352716, 215,
      31211882368121911198507535030784832727606592441520763011343725041347694,
      38472055967121381378418556780414280607727807284264967160771356870950035),
    (363273, 216,
      14611060876219790761703915667934059514969760463250445755596140088292471,
      43362549880688198791687396335585472305642107909635910501643828045715244),
    (22134, 221,
      108481250939093645078751009969019743242085989742310201270041136253744219,
      3221601436232287773829468262143269048699727119238302925185989199118857),
    (378312, 218,
      125775272000093610078363680831146240940019115939650120736747305527890717,
      37579585765182482398907137443398603057361153549705215329981046402229809),
    (356145, 219,
      137031297860147877112274117045753174749489585344233080664066207142946197,
      254356881440898920772372095040572629868543023267697238835501101114394621),
    (371058, 220,
      342031027987846791619349176240337341455872769109594956983078253941835434,
      1189942060216944085432404403163357282707110501826525311946625531453405064),
    (351330, 221,
      204340606241129535639066019403567690781657347177390486843888336113784811,
      1923261897153422386266316664046053466098123731462566204327850402726071172),
    (360345, 222,
      4130486291686711044358128432842175233898160143035779211269110411751174836,
      2916645265817645882821655358465926822218924775079785988906287322429363162),
    (358026, 223,
      4949901794052119694771137114530128969665302904350203961464139944689106682,
      15873092019088272370257859783678979734042820715846870991148797254496380540),
    (355353, 224,
      13487580958999384107161250392890411521039065466954533600990190780333258423,
      20225831177235775514842492620246868308226863795513416059222391754594241273),
    (361194, 225,
      3724570280150698169886713844394438738512929838020949799214008409038036497,
      43565965394909909259682748933670789565942962553146954394996100030580561831),
    (357717, 226,
      27599555572079487991302205802873048352411529490328693100840935623025821571,
      98827046277545759797737776265045572318377127822387284421769133357978722027),
    (360456, 227,
      18344415210487074518125894553417206094343438188287169093120719526101103403,
      107287146005424551067751585648146765232359652854563072832187124470177997319)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 231 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_247_262 (e : ℕ)
    (hel : 247 ≤ e) (heh : e ≤ 262) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (22953, 232,
      106972616089285551311639245623516179852669844399299330279089985981557523704,
      363793928594947397021723698795489191050422203625095761069629118828199765784),
    (383667, 229,
      306955007578392634305963617455967575236590829060187889387694010870430293089,
      324928046209276216445062887252416441066471324958945625700673671264725241637),
    (371667, 230,
      779823533584521932496819839585618127784350045913526099349162355617037895223,
      1283774287743520682008864415301798083079968292688088778965316090868095999465),
    (354195, 231,
      2106677735847182457201429102297096300135900861310378623295106188131074268177,
      3171629440580963678127560292718070822216811551950792949295418716454975903584),
    (366270, 232,
      624238677877517487694360455638539462803217807380554714273625016637325600508,
      8077262074074216716468064166955723205166502101279336312396629752645239783489),
    (377934, 233,
      2794546772462444764895286881046219381112521132571201065614399063623214944688,
      2819760150657712178491036093027223592856672537131278521902468160559706960457),
    (362427, 234,
      5761380416741641265054144422289961666195678228437306986461839643243039379617,
      9894879205630849096956313608063145698775596457415153350169554474630285973776),
    (359331, 235,
      27389565389046790864501975636272602590049582829518727245698430928645959354640,
      64350403622961647018353328266701642053413952451987488953798915638780932927053),
    (350070, 236,
      53312470108657255811776532929045481014510983727422449715031994679140789448887,
      149920725801524427476279752115723071990689520490380272500685006134348057507553),
    (366927, 237,
      63957248832254493380382343949627953871088739878247561940215435250569635247224,
      311134298408383663067283500170323996682666254807810579456497139333244966019693),
    (365361, 238,
      124549275702830652025716296496518347202532377429510754521770508117489839265776,
      263236519509931848154984171164572430873631935282383073105506690342888707136415),
    (364278, 239,
      566049752654652599400639049018826284772159113536610122373373938138005133502045,
      741674719269167405721335897785850731901353874982308934131857518228398673943630),
    (371238, 240,
      608549560206945681496583306730606733399307549940079269321218870224204573613701,
      740742215496499999240881878924026752451585641258637574606477478416148684535452),
    (366510, 241,
      368462967144090273985292384229505146757915490260828588130221957692975201428036,
      3676052896715285735457177344085847373383539721276878722754834818674103590875722),
    (21942, 246,
      1946108145581979205241389125298935462397054784406222236061714524023056281986927,
      5785728189502447989485239583152042485727075376274654585355268596890991850397554),
    (374676, 243,
      6552204384776961331684429021372153160823707912339910801072318581745049367774815,
      176354963477393993575453749328517937846124161574264386229948082073250317065573)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 247 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_263_278 (e : ℕ)
    (hel : 263 ≤ e) (heh : e ≤ 278) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (361203, 244,
      17424259371088739735287317094852733257367618192677467893439784498101141738990340,
      32079345869357434769737893948280922659732805884634381609213339348686860013704293),
    (24324, 249,
      38634696245493068508338635866471150748967908903486513875601645360286176809767896,
      8735422256123474955602953683668659711422571594861029265262174912957685725342914),
    (354300, 246,
      48920256396175546054477383496743602473704687072968539078818317959578955342829537,
      14642118565228962137695850810565364035472827776505338324497233563245675666060824),
    (353451, 247,
      157639049595153037378592565338591444245660569041189219364718239980443322811979280,
      233038324767513114030395331818235882421464947000934242394589941139961746660641947),
    (355509, 248,
      254642388635046417692671515118908187806966553527603679058570739395721636743152136,
      75696952472006025812592173234350206718361172304204411033037421698850213536572529),
    (22554, 253,
      606160124328663836863875067485047543539387743037377581286437283806907262623845997,
      888591929059712899580566298449245579412126868660798667487641309004560873550661104),
    (357435, 250,
      1172951041079672596570003369650007697808746830539065152617171857353620897140462507,
      688660930829892726980840655259138263286643609584270977232818976627091287895168028),
    (352863, 251,
      1820224953685456433305559258228496475403811311865000723861339218453888312544595720,
      407646259028523801955927679825248427543758825053388643656645908702359550121366263),
    (370938, 252,
      2676254745765806941484001052344556529326641235706947129780173351947803765454804059,
      4526566135492011706450930108117259816404142979919877123647545691386735040590824961),
    (372852, 253,
      3224152757509477216986005268867441980167656703716575199611437860127959333424972511,
      10837881692998139567282370988586569700992630531623556135382980070295795622062902193),
    (352797, 254,
      1333284612804733297124723883535986587534868180353030111972492130488225755079586856,
      3855579036338343934099367671319540796742043370362666360246612664375799433963225990),
    (23850, 259,
      28443074289271179058598007920832329998154571371002620854924501675424795417965403996,
      8738107010429901453628981510185173115453365841067105164246248855362946801870701595),
    (350175, 256,
      64722485833394258226201240024358712751155489970962092589388205093574089953740625419,
      80434557327714700720273024419203875687622877600557573084443754105297634324087746308),
    (352422, 257,
      8805624551244965611928434062647195416978785595048812251697637370382656948973933852,
      298987294706088299229525718023225849477404549005725044216123462814099471378609859322),
    (357210, 258,
      35461211282928782747035200300300289333216987380033483179002434248667690638435309046,
      177191815405535650103726653344890171442615527531802083836059371208227536523388502724),
    (1422339, 257,
      255961112273815868743467189690363738238076907725204057497049657536338245061669549342,
      106324405771396583394351729361725542869509159482507113290505206390039501334692294106)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 263 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_279_294 (e : ℕ)
    (hel : 279 ≤ e) (heh : e ≤ 294) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (368859, 260,
      1059920861526379428566317553381914584874989306505498395398215758818389342130644555409,
      1521484800222129465728238581089716784472335578363566543043881875281500307647298914160),
    (372219, 261,
      552144844551296413724782352063116785689102293133397543065206464922892061719198743579,
      902395002515647873863991691921685613688325314918603751950336147889202309939069581968),
    (358572, 262,
      3254217524065031055428147735432561336788382574032771454240447389200362248102947917903,
      6453109253044364583613670749647186416963926155059676528129712037019226524799314014363),
    (350313, 263,
      2734736425249699335340636786077200860860033543798811050558758869602983169020266858396,
      20058771249891088073094185448469161487493543690765887271440638063477971485858343958145),
    (387885, 264,
      3200851060964898985365051413824009069838943371976313916361283507600545716818117978250,
      19706400643425284674882277040145716137704048961486562775788827903911857817381236758196),
    (369909, 265,
      19668716580328870451620268204403187547745128828459066547712911280763732469611071744017,
      75580724003050569077629079128926455936161693909098378805970068859573134819958340502671),
    (363297, 266,
      53337911664329653321785763397823944166760724088701947709891260199394516019889619625283,
      108569746589341069039538450374173043822463973344041297990143615580097699042591410040272),
    (1408599, 265,
      15445119636465291564187628142914540833175934548833219160495608856986633490947730168771,
      233018045066571898123726828735809416624304319615313527122505276613717660084383365666544),
    (369105, 268,
      243142512523708760633601747171517664295824777561913928357893333627587900873834199013708,
      414897349504421376274814664340211133782846253925801111292811871406105969835961921499651),
    (22575, 273,
      29064360487798893336189067342148033770223284040846615486528700443287468389781589438445,
      823748134287690960886848786253500933438645843040844291829428157212552221511050351443647),
    (350142, 270,
      448373095560653605594813615883910366122296871630075765744581507126559094432135958496706,
      469798781649378391597801928677993324232834029318300411744736121219173156817189996780550),
    (22995, 275,
      164232056163922583332564434201104077037757116257217209274617460760630007472362616389455,
      4877758647877341642344707504487465564187003419420401387871149994149083289874708977479951),
    (359853, 272,
      2928642855828000628598390606671900332530517921555344580407870931902893900679247360557972,
      241961024457914709767141661446591522244944757243568050910112372831810141537173953164191),
    (22605, 277,
      874222675400043375738123029848707792135752895039797215619932660548506613461243112118212,
      1662172091479654156122671417804431099694410026699177179557086389992406421422676280547912),
    (368916, 274,
      6829958072423587911521024539527511255735102331850758660943180628887316454833625079217972,
      32829747684259460138928867933577725711624771232487748125434201406110809026413548509697846),
    (355230, 275,
      8794650399554773514929407809305640655157559527371525807176525280521772481437171520084356,
      15063709619466287725398353440985604412188572437270111956348678177690571290517068999762766)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 279 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_295_310 (e : ℕ)
    (hel : 295 ≤ e) (heh : e ≤ 310) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (349530, 276,
      73967861892040105009734675798944109589882517782751470421261399512927491194594137468078561,
      117365954395001714165481127927175797767524856556747069669746223157502738341123032600269526),
    (362394, 277,
      125661448549301239728930387614222354420658301136894607115446382661185136218711728966080831,
      187808325625204650502258750408204231461264332840366189670937960236360892806802398800569971),
    (366132, 278,
      53370431059341103997495291969755147989020625158141690970746174969445569006040264459679608,
      7212079011214320143882819635625428953230823052692159241084333602747563226454657201957550),
    (362331, 279,
      663339801104173525318778608149152846425098867954290818285213106791447648609551712200811855,
      1319581809094809814256911694778167874898302438245810865219241967005347169870057461506994104),
    (350829, 280,
      598883790088839871984981172641566363511420603087173123342276002375440467903663661970110570,
      1544562746872714981056764425731146355777707354348272761302122061293075933603032857898436673),
    (357474, 281,
      1283789418337965889405685212141488682089375714045884803235779854688043996625810691225059130,
      101992913928678774946167983139865496080612048796477802411343828382788811876059531876835464),
    (350436, 282,
      4459917334971438436974937957039316176902148014087446579299256969770838216447274825819643697,
      8231337083796134983460845856378106895227264467610917464907764849428445560741364088520753350),
    (354006, 283,
      1127301166691398527059615073748389223339808000687342890278395877841469197573989782554967226,
      2903220596420330449390620939938953929713734682512234716364742583958783018093432733902476606),
    (367530, 284,
      9415453431165726305989859089850516832727304069903911344113869041197331512507116943920995830,
      6709056901232333117408978994880069570919160738384560190661432893711046439382972306834543053),
    (350097, 285,
      20877283351280448529084189055516520909063126371566286361262536079764844258209432328263769149,
      81150560440028518064921772472757313166010995245071741149122176654944217699778634399036900759),
    (387612, 286,
      87148477396099912339397431770318050577895158008240375712324584646281261838303040957276145573,
      27727398655027326882060955224874607792392222338017506910952528761924806180730590970065500615),
    (360045, 287,
      147394988177579173505470732989258210945993615308985904626688964521710771409627332772176764039,
      24089190593061883177975286602676765112572520044705172918440199925389404497163487785579822043),
    (359298, 288,
      86048518650489151337980809961231600402136256095363015776806864175306342930599080909602805518,
      229102496776439054758251011022823391751733530520787837406239770978938800512908944646632100627),
    (366852, 289,
      716997254032496459076263227860337339285283093243522527987852450898243424132423546962196497338,
      618282840763894084784837287626418644748710708874410557826267354066203274997699420086984752708),
    (378522, 290,
      898708665646948880115115149161776412352789805919863762543283574944078907915290499482082901213,
      2136093727929682968416485704435048058428677892020802289775779076368304240356465163507558498204),
    (351336, 291,
      2552664810566982082981995719547065538248942482259641548288206602781878166172087343283577769426,
      3393346468066856034396556907549221388911258362458737773552714080369187579096032393093845898209)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 295 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_311_326 (e : ℕ)
    (hel : 311 ≤ e) (heh : e ≤ 326) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (350925, 292,
      3274730679532149006812642354292865251541844454407062237034332430394304412611732129374755841397,
      3478630182630232098255459101854925525051605764443601850084511192410996219622528844910656114538),
    (1448703, 291,
      972019309781409867808944460394489465547412418562091089755454684205927459022161693022628502735,
      18606300685867041027718721443350211561658185601115020109581739055098892963741932912154395660697),
    (367602, 294,
      2027690868485577213698423240363944665648596975051740763854136429082021182934931441235327352355,
      46578244973320232869128794673898028331897707351594547529158304173266837691924917797302692618177),
    (371436, 295,
      11801445464500293944461912752629933845598190111879211340568155339844739612722495677156111533252,
      23868197860038266622832437319989419811424342396929114123527055818507748836164674551845784625242),
    (359874, 296,
      14134392740084284280283177275599953921086539211840963359102583346162371655537002310493218024791,
      31371930700942898850344511500328305740720366160969587122451928162013285170583300663942901592662),
    (354789, 297,
      126872162111289095855941387703602971711842129387903519713936317665509795490993232920631563366096,
      234547765438617928157741757294519828726944923920518811536478965450753277655118673946589023814758),
    (368826, 298,
      255726450833050719511525013908505326099153664121655978425151391058649551565663932763415955306131,
      588696268278693689543392605371289044029829763334441563223569958839921795878656031634358669609468),
    (352695, 299,
      167616045736066823995954517559969420998085502271809127304306437523649130554860004746524479433356,
      1343084421341193057608575290956439105081971749889741098024565482576420062463980776884549729393588),
    (383859, 300,
      1099503559368730009986075404853818590045423522124034633651590436874988537228880923628152771746382,
      181796358599689205294136925673418533760808553559860384092031154364964617377240379163062898306334),
    (374262, 301,
      669053625357466957433249221233814004354316400649044656805806582638125710647636602828003055497837,
      5022360624851353415036632644747510187390517162573644406847265188980246869530174693578742132177646),
    (359391, 302,
      1867106616827542881264744741704566884788802315388184358870585814842210769735529071908670208579529,
      7824822451970857022115655978070050272813160917432013982752230504483334099059330087045102321487392),
    (350193, 303,
      10306127676719493168563439455360125833224856263097478368447103118503521087555641102905887777132510,
      22328808459863649690379055093721828582102009317235336881194823421907349367380179995366588957850286),
    (367635, 304,
      11887283249884225749747194925637401109856760895843470399081314099792203295664673306276026282220874,
      13221072804363296338918788961438900383463991224385834622659770992594826661525480012004733744177338),
    (355905, 305,
      22608708630369844710957356739790614430274052620871665053438869459966434573598675244279942109744461,
      11800294573104206355068564342533093256562564970262085809014452421111222653761887791979351259140726),
    (1421154, 304,
      65387009906730721027100083659631024587222847053642525920227794389334349344615155622690086251690417,
      142278663420315115946629815305602448673339358307145476952737781294261549585531712633987100635077680),
    (372180, 307,
      119014989971445936932358940248505159648946101391021235622146232524610748000540772696035295189667593,
      227753279921406285904579050812608554545941000353203585615098026570989115894500304813147387564107622)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 311 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_327_342 (e : ℕ)
    (hel : 327 ≤ e) (heh : e ≤ 342) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (23295, 312,
      302078142366920111860095343493201498806992700538483123073781963150255933447044358117642824030916136,
      644625683396496616940378344995115249838337512258795563730492574924001458539570276766785297630374983),
    (362985, 309,
      365567245250378968094539314181757931815075893375082960678293551450105416038136053815942008979178839,
      160175446338579990848026128331149086315096572725088679244634090539164221265084956142517485388521266),
    (376470, 310,
      1494907985740724317142265752534381811922676999149770483843151566548559049397023798956863577213068709,
      2436760283192655149397645697038634839902920554013393876603095252197381405906862667323159162655368559),
    (351666, 311,
      1407066222664281307585870085966388170882374918634295952359228940989867667470896172178281304510422867,
      5038419684122874235025641399884413070230668237792814233385072282030429252292881581068106939858556468),
    (391050, 312,
      2917024527355959040032218521739851397093477659585989852063071089885373269992888441923782224772961951,
      1971703547532616627167042321805734257077814422727797289039076441177917846719116491332244449546485134),
    (1419810, 311,
      11710068603611297833515423738731108727081942481812411465224714121155614096902332047144301505342812646,
      2099409774370025675796438371516273359826874842984509297136426406695688175132063223554813484752504311),
    (354831, 314,
      9038949595670454234548294741434675615627198459304454201267230697520609243037911642467475992812419891,
      36634755076933710070540785045299670097198663841841093417471701555777924335277631542711908480543030557),
    (1439994, 313,
      14801479104528761342846036893978641116944968103335869829249520116051164357214154499620508526231219788,
      68651962849622336389635240416886384000041748836068873120273098852907579706940840541226732382954773684),
    (1427871, 314,
      25744083693307629389415388499356525758767965230646309408928516399764096438228984909746267294548041379,
      29589824020560233993937959534344071335263744050859295092596206554007371397709055655238327923550136062),
    (367644, 317,
      53373769372575820717211479779055597196786109304380027115698526414239816102044273780489669121218659279,
      213935014564922492425882869119760564569263436871198068199091880092549984487238895591862189251563541975),
    (24216, 322,
      83794341570357902551429248184114405265705839958619823112213111583906936953935862463420884734528966452,
      353187563207906064327989232120839115258404103141266964099324989936702585019761679707743268451838847877),
    (360285, 319,
      253316654049962494783312997329766468959851316758671195457304356694254474815063798940418778640449427177,
      563299129217550411695922524279102004726469609321155680898342779726118697187529686001877359978982639031),
    (349785, 320,
      596099835646133281961085860411060164514321509749319335187262409102441867975020025953946327899081473473,
      2732831002918209149263915865000133418325829919134518144862303268736845670063111109472539988937042603713),
    (349950, 321,
      1319768635577229895658790588534775068640621526414026517749958717995008967061123838095871509672017644664,
      868798496202650209779721485833715211275513204182767109055890008926273662183794133443472557123874560995),
    (351075, 322,
      1044777396261359267518609866698725694262245806003184461102298619135530512165289919097665224350019383547,
      9916162958167624977466857277999924146572805195108690412091090798452175074405685389619070980695643178354),
    (386373, 323,
      10784877764862198767828906302709224515867316439995494489961694893088228803969902907076389764941848009613,
      18627822351070371457754525344427049177368820180262969941862689613829222640482335250722376655539214781072)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 327 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_343_358 (e : ℕ)
    (hel : 343 ≤ e) (heh : e ≤ 358) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (361995, 324,
      12536224991945983011688978383577272297175266594544598811368284656874949947576374847356503245157017285614,
      20410606511116415807929062385222154776242548560037868618457726739403808953219874242655319674550945370707),
    (363954, 325,
      4078850675809868376965246466811788459584924800619829492523181321627289055439652045996598497636140789655,
      47054406029931936356443002164565555467163279382483594047476376037365618125027516727167917580901828632445),
    (371061, 326,
      64970062649698857429207015375069481420928074482713190738399685068469530252848862981471847320641506049095,
      50664495802856336642560898175559824165647849477267567807615277726603173022679948140235313551046257254195),
    (357513, 327,
      27314799966701259301656155120849068973316409294001213704630790281718654165131194548639914247242785555544,
      194241242238018031997244271467900050594756934101336507773205604851208694200713321825081221547561980537652),
    (22230, 332,
      127906726252511220150869216722183862815900086253940077265878984592577725513926971167125110957118348892884,
      658693274402415646787904105048697393504309934122631633305694342588072879748575011351396929523911387303853),
    (355212, 329,
      604954493238045509053634892335834770796381459965713989268047626819855028510412570886788819066448665308718,
      496235154719308396174076819920455760739648105538604949677031170591397327389740427394629970645379185905774),
    (367431, 330,
      178643418117119514517387335619859831543305281183071426616594114155598422067187953663884083308327727064750,
      1438729148434842886442686714916041485923518385326404553968688187952459240739605248975450070814417614881605),
    (363951, 331,
      691817975981825094415161315147497113166806896866632821212306500979186913794403088147412134911517757493613,
      6350499676582775415583261389494986029785764869677588725830989635044108322622524830621397674722496100955730),
    (353673, 332,
      3654071049373150794686021367713654039045930452405142517719184654367834959295064298492333351076254320313216,
      10225011742460672176249006856549048087301484362102692017690287288143400032967502627588834894537580858882514),
    (354375, 333,
      749043615054905209597517544320396704578732747708638939945288978666272097179698072715913783786417085501649,
      9682273354175801455678730747094938781020365828431263155727531124603056912661516518461004957410540547363735),
    (1412163, 332,
      23927576246367261188818889637372940210440881868302702899171608261131213343788392747062578195060792709125449,
      47698726243546625518706715294227506808889018291177397600300075621582880247631024647483359692123662071418456),
    (370188, 335,
      4749273217132252328909926082322960807393652481470097685873445561533334404537327055282435207085668904033257,
      34582324530738333307530399019950870434610982400276931479439787888192966173082006800954400771803209386405423),
    (351219, 336,
      25217659592243548826104357133772003861951819349207677878341583175681270003292475120108631361672490771783004,
      106546588907685795679663729953686632649506402024635885751233155028615079654457675493067096326458796207258894),
    (362100, 337,
      195001864977084128341327302784517692193322668409210692732748874482744908090474922760861966904898174827556104,
      96290932481015002359717566879872366983285127620176760896572938898337207124492206922656113007177477550457574),
    (372762, 338,
      378430000869005851010114776313348648591610694427283482755900676821336526257851984742940406641373027339475727,
      722174488000186651877103678489324574706210634888650808034825964674718608985039762640535879496642558779235266),
    (22641, 343,
      259261714004472744116977616809963753165970188806223873851702805317394210134735501542021205466666671838723504,
      354424371384877158367217004982281505807241435008020914570344891833016163345751759274718848520242411596845649)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 343 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_359_374 (e : ℕ)
    (hel : 359 ≤ e) (heh : e ≤ 374) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (367578, 340,
      1092219901387579791318236184799691423272011621761686464456544396354905476229167991912565763040250186825447535,
      1084850351651471072191429634676391985583475643547551737627631330864640591175441446399509507351547353777815387),
    (358155, 341,
      1918605883280918209458562663305156719288588206463136041632677689721779812425663474009723972040876659367227140,
      5485692104347951750090335291949754023491105378710927224349646092932002304255259625587267501177965649180036621),
    (385641, 342,
      2045510354879107258901290949242647841647784567443884770813836472746047258403832926557642992923769299846384195,
      11933038101195819283947132717794387437528469942326094798501151487535017163320842679624817388636862126904790349),
    (356526, 343,
      6800734750415150479190055156618847175395126162283460131864299012430093812758155227247650113867151389639724857,
      827967849330462293290306981978572775325754847309035905442097555461672318039925606792953980133775807444716775),
    (358983, 344,
      12890228560892546090674201926584138533178710249115677616120873594280188995664021988733252257712851362084809541,
      1510962939246671989615830760317032432254988264571000483375064139126637700232702680771925194582348052432590208),
    (389922, 345,
      45063283238941504043447650352787901136479230093967074718873655531685593959663914843754041548736102265931494585,
      62305092865807287072473449704931582165785462932700553945299987945592670762165116266291468574019523699352139964),
    (361596, 346,
      100501383184399953344497979129485091293430284646962700755622404826010025730660047892775493175612557217308491012,
      41479890662623474551887514257558679266651757111854682788984806291282405471063021629715493938295460321133232200),
    (21858, 351,
      18518744751858587414430298680138413591040851715553431786746652702555044559579134359671253958156618257471946012,
      281105943304389180866835375736096972213849046751043078387350921478190824782335581668611879262246479123045768155),
    (22743, 352,
      28448414376471601571630850959204264095493928774863280837596694202294204501849617357732009045475256093185074428,
      474087228621016229826601531879715738698172022618452814314249749373702764382159443653850609340559954855853680750),
    (350835, 349,
      524104260485129749561082929443492050431095313000928805513087705964658376416556276359862004480446650691358977078,
      959435788404338936719400046000358568483322314986457025388921493615324456658667423725876372724453627387390828705),
    (367662, 350,
      456698065824510754427071411639180774807608590505706620966143984919878982159231309852451522188378971400302966524,
      2990941796972538512695038206413696757751535184606491804329878725758745990334032259778975099773203884016903681071),
    (24531, 355,
      3217968801116111093180533680325861763137313670811539085695274401091363765435770935477520472751899464265936586999,
      4856502954020931351684340452275392586419507210547130752497182565464851821755476187418171394353376095566471841823),
    (354753, 352,
      1479952363016739807659960694230288083688061611153635239739101400029095353576405905095559758854712778940986715890,
      6098974410652000045721886307991225521079023629223188667453456068865543992771549630121989882565670226024254070342),
    (1411353, 351,
      1915819804250584051905517574171491374770694180054451849386639762167097699742937893988165519653369609344183760559,
      17386112771947160725663587265325233570774779450928598473337772440853749907454619312904752274628127002199788063210),
    (350991, 354,
      14315268247367465473866833872337178431882681050374736809035768852951953442462107884217964252996312908815192962799,
      47906673128881700558488318012255320424071417188043621784364110023463849129632064010561699004704104920166484569697),
    (361911, 355,
      24117260081842898669316850657300422800425422755108933624504528181351138491162211428187099453932747306853487805411,
      63418883280928908995026271206369719820522195952015573149363349613601355234108197055866458809105956976442292272072)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 359 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_375_390 (e : ℕ)
    (hel : 375 ≤ e) (heh : e ≤ 390) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (352818, 356,
      93546344815843379882542239620555489344861872795510806662724430193622517562661730842036822507206909831246142202304,
      12411302182350877472584797868530607643822198411434231581993446656541418787024001344826904536008191973163646960341),
    (380865, 357,
      97707517891757718033145690503486130832806601685513360302062499957671780012645295509363365425498432089882356926006,
      87522057761856748736646254036097318479064634504763265221013464595164778621578041846503941614740190732937022235186),
    (23910, 362,
      41332082241608991255743042647301964892064326262884265267465870187798926840132498851283746197829250497073926737926,
      473387995243166974878102176412743982659551330534995517160559844344202422190118809298289776040402653107017256020235),
    (351303, 359,
      686327154105814857425787224463295925848980734379075207560471308770357082596668834178646735265072654587519631656155,
      1552427814798863363676157455325170730526939468607111416612746845984310807095914971509578475400884666232374191360314),
    (351303, 360,
      1552427814798863363676157455325170730526939468607111416612746845984310807095914971509578475400884666232374191360314,
      1454596676001803069481258588333974067655061160019896801201874723842043912140717852731189425867543353639232977526291),
    (1430970, 359,
      3179384870746589103853459273635853273351905739560311466958182218985634617464139724765410264839945993486220298718997,
      3537712028766890986260862136136850986832843899771291041800303154339490192598404376147158659527919866583230435688229),
    (379395, 362,
      6218367904306716693938789352028050611082515064359218425624315729983067873441057118352953855111201450279169107760755,
      13417301627685554080776214246858735052771264115265904737481159796856418027992713639133038380668701462188178540255723),
    (382575, 363,
      2086403667756564551593892009168654515150079188283677017080246858983948224041591739135778508472402145412009827021947,
      5993253059205817268208800108174004891162837390295491756435701561510235137421683335173013621866833819756122813142921),
    (380604, 364,
      10328480470192480819793430545663881125021431243942200269044923921570720804148237416419431489032543589903494805618319,
      11544606926345949431504398238400738251600868105435614814195895470721310564095274445228951508373708810377759558790050),
    (383460, 365,
      8216290881228265519408463251318491544932493106393929964928700923444956163392162811535060403636413579718621586268850,
      55243265604663785393365799671683000970907339507061980560407755741424003451844243415157189048743282677628039863683005),
    (24291, 370,
      72058831835910758792945133640578968835075896621548806714401118773595380990667132476565454139204195458883867086818936,
      194547443499156657338068755504179765912750127022379908034669535718727250487081263916257756087875625533261063033374624),
    (1401834, 365,
      119236077352770167533138468007218480064317751981264638044991583374657407967947764659766209241934117699687905105048524,
      181534410780425777640376446132027160964423522898620044909231779597956240532166586428871374637188723328586202482302615),
    (370374, 368,
      38330708799750984270650440106186265092894070455065482169531421895392756485941274862293295690156871810528497913974738,
      215227005730558365752015467499525919775968593022153233940341600868868623909892925772145845142501609898382044559088596),
    (354195, 369,
      368123813669285125810620539708233787434563186366167745510995096521384301667425749699236995571578882031108041599976396,
      1263961554343788259396061490176494848342990163063659058556103764829767100517378483368639174444010891638120180015841216),
    (363420, 370,
      697513145457821931911009064944385347181681408764406592040441461571595405413888427154584115818233634673824450445410519,
      2222720575126221368746446252116857307984775872013741818402934134403291388562230870759054472519399530897788507147890357),
    (392841, 371,
      1077323679347118399246952783056733816647198078564016240078495063432687814126805570655256105455632763402387597500218954,
      5806882200343733220414146490221532126424245494058309861869750030305175813740095508377085668998118847928944541105317769)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 375 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_391_406 (e : ℕ)
    (hel : 391 ≤ e) (heh : e ≤ 406) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (356850, 372,
      2899949479336009276986346501210330731933953838165938499775264795960988652794118672824892100883388656111628620795270474,
      12179496125581793040549385350711128898398164831306052834081986604483103945521443164454991212686639614353699775400706892),
    (364977, 373,
      10378488031296635840334995016482449384495508578567378671999935189188464712089235454844941735483711194146189619323134411,
      3186129783633114787033255586799658774505613106257667679538569711410409718164463043942782827963630724798572920575670911),
    (352755, 374,
      5129546247922380672990524750184567958682587964507471630506950286171547191962704725245256808121793040541303060614905608,
      8864137459516743598573194683580685438531524985074202439103450515142677318848528784814571597226555025745257347533113766),
    (350490, 375,
      11843979870650452299308614809294123894469486559978724065245682557843176558409511784348001760728012539419555650282248683,
      82104937360824469750392773971524778420544630852512565941641912880868181775551812667216556654853882622976999066072219802),
    (373389, 376,
      65286046505354175462761976679375320507156459230489445155685214751814009931433385072350176587340149208285030235222574396,
      147740836464906389675251930332662051742708477082639355549588926545605093095839120783462546196696274807021600586824647452),
    (375405, 377,
      76707294522837242494457629762872908125458929655792799297298123700907018606794747982443452856016715043315889600823128645,
      121130608409694356284616625725976138469986766379989717768570880428957216854343710070057996774747530305229589932250889009),
    (361815, 378,
      237114272253428150012517705697038899530442737636933455449729678480556208782135878843951339279230993396861112807900836453,
      311694961794437231346086219451257634359971441771370253642474937428728804260645594474760928034259657062487458730848450663),
    (372645, 379,
      142066636472294290077446000785006038694744529876346570818159450665706168209661606235043277890963548934347925107038770933,
      913794491108257559280729367644266429288699154936018236070755048267910529971230335577396091395856866966229758880012124556),
    (24270, 384,
      1605254071728528606312588733036880982470175366294534762658642120041825877740856982518730067566497667123431949746512067737,
      503682421768317559705388222603672856979920020320275499768928984023677751853882633519693430932161737097704494909952672840),
    (1440798, 379,
      479791627750203867299554179104095706707486816901383503385774349044203830872526922323197175793936227011204754364717618551,
      2333703671690675007026335254030708126076859936727831640193689384741688453723181866462416352661900157094357800084798823323),
    (1476375, 380,
      2159996098496577248480977562794934228235864002684981305408586342645305139483975534563797581289505027977510743664813177916,
      11873958703452320162356865823540581362654113182824064751951127961897734542202804375381328928310156645238105771781437549956),
    (364338, 383,
      6080051575790150116946048351211964917917705650698513177601931168994377710968865213529208297441855099048326037309508347001,
      23582902733068144322123619413865318239460743079007307545532595195082209228240373841312401813976235642862660147984076849245),
    (22233, 388,
      1105380599415836372572081836740010843641542454631377001841350077036581760355537837346113929633345222486565658718475135386,
      22802688503500341556943017042197133969570272844709090933423632428904069779216523833706301442264139246600358459801582124976),
    (354315, 385,
      43681140204225687556759703848442366462456005292249303721003269321222925615546241832327318778902577710943063470789862959098,
      79966928329757699530637061349244873261587797009883206858290705545936874311570924182870562607048820852995474505471873824406),
    (370650, 386,
      80845478701064749494779735683482068090729430489869956753993878703759885707505039288569364511817195808478034853283281072136,
      133941777358724138706847984747204754898390018115457667590629806007551684665699600535691896902953977885886739491075913588835),
    (378708, 387,
      77265485604703950645348052031239566345302103762890383730652083237185540316916322256465415515583978189900592869186235506738,
      383546507159006241345533790544080542455787773427401353845775696736258582445153913927547898040823903851355108830248408364683)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 391 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_407_422 (e : ℕ)
    (hel : 407 ≤ e) (heh : e ≤ 422) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (378708, 388,
      383546507159006241345533790544080542455787773427401353845775696736258582445153913927547898040823903851355108830248408364683,
      514724512980718974496425745551101234708606233711116910095434023705032688987789652008917146737861348122145314061173548761612),
    (355080, 389,
      491084641389004505973889120984726111202465185529266434841808354084609483218984111799647480889386880014590432208064074255215,
      248147989471239697595631289550480485722853179979864784448440718556549115548798471210424833696861965785827585128448533761437),
    (24255, 394,
      1050083431117479827351858741061461221847868112389741338642354227297001351225077574928965064693356298538787801731345812617463,
      2726490012274759759847802475330145363010116744046441886539744672633981968429766280189126423688000515673414215237220350676171),
    (376041, 391,
      312408953970048312960359071324270298055038222086738789890472864893006096428376840595394215909082818879720228139826635609229,
      3536292416414739872838984703728571607632373596697544329659507101983355682510183066267343016646685656230489573857742000047057),
    (370998, 392,
      3060612044582277141459888658942142509876331084310485825664690936341041906806532075719042777324912743136023934116432908454201,
      11621376031418592960934795289516404991137883650488021993911585571406986672229812803406378677314188749318094210274349388229909),
    (367455, 393,
      12056113221527850350702937243409684982889511164819628060294430981291392813840413719255455553281339098545699042259728356273341,
      340194424488172285437937398316846913542122419749543733053594388847483571637582384999292093390406996236289452978439610112500),
    (23100, 398,
      14161353961324784377160626742356738663431359784122420956887645247081248068721895635667975213674759858399071536676918651620353,
      56784828098059401378903210673520612516534529719097657472916162870194031008785546821521106543818343905848805853054756212149706),
    (384615, 395,
      27528811687436437570288113627959359988903833495946460899455905231385022383329623050391778491114101185948558108513547436876104,
      109805574098400087552945770211281287566392244882060527818839020543286988079458616345461801593807938855774295560590432168189905),
    (365178, 396,
      58010115579118574140197514475946789161834778956286159667604026823081931951524303721279800185648152243334569315947442444067139,
      129345787707789987938107228012581841171979075866370141998863481290734396373270865803931096442888733638123699476698747467645889),
    (367389, 397,
      80622174786542646380595829480035854830136432808234153151102729980721925673660740591642852321661589101205581378736468100891659,
      379642478518932924123012451895124662429686162494337462828650460968070851162835840385076821777666432563957874966531718786363255),
    (374172, 398,
      365017896605692786887641166317644754111094731363400292123803112576189295272797445217130637553519978967273411121045786480905503,
      953681000893506821081507334330356280172690021789790688983315434785018516119279561874119261472306957910368973540304537287815837),
    (1409625, 397,
      154128340065964603913177191413088226681564432891218961894592584971988212374557698085025275457588400680278504450331833626780787,
      97219678104091483046895362810910384987158206149369385990596105882806380525458136480785006695067263935255323043914522244632702),
    (370308, 400,
      739700935403821842350378442101207862686516756907771965945018975135795132890821917222513061112529336357790211380359340721618754,
      2095715784435523257051559555394254555855432788048205441792182390077099067551518073966767312345031747146478615899051635800658668),
    (1529046, 399,
      3242995339058189796708530335775877907436294383383873330965575862135301659298418549340339838061790940084095505974677604607503327,
      1983975429137515455953153278822907513765540138664569554599958890654307174414626872588296898320022150517938902192060467225393492),
    (359400, 402,
      1888051356761713412003207722608363866179230088739282871852651068336506784325418770119764479849886416688187514053061004442825433,
      12864882204909540079270392474238120923678125229258779753994116345198620866463208460263242205791449288155690639618269080255110471),
    (359913, 403,
      1437347240034003484178666738191887126026248503619587825057458250871699724133590583789730869899523679190839296668113957436826506,
      27538050813359784603966717887858597290268402367308224559465750428127997625967826078102265801948829364819333687853803949981996924)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 407 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_423_438 (e : ℕ)
    (hel : 423 ≤ e) (heh : e ≤ 438) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (1401015, 402,
      25921827737812475962319795874798799950921305267998844062237060742273949727357656555533903569690201002788661876389418439513187518,
      5556780995557573692962162783362499923218054382830439547129236503479269452786258912914977357687757741208278308522858444949572314),
    (366870, 405,
      41646979689005020687991718426624655080793997438021501660021401385805655872782522464511680689000692021742579347610048099716165829,
      88061668710601605316275246465044371160779775217416337024360320130370374748639721550769758849352270580398984301124162330617174099),
    (369267, 406,
      113266789402147861700764614626168206487077435054371630490274870083505067168188147804495940745151658920977168591714361386465122951,
      186888060810139513396799449236825122360189126028262958531155987876001224240303663815068464915198991113081549697809672371760991893),
    (370263, 407,
      117510388110833753226228105085031281682422792414952520440948839972954546820890790982950037334602673941739005978239992723076459413,
      45966535891328620485114034840307188680792512097863270107671264417365549071347201672839272616558825739325347185539564180101764104),
    (351714, 408,
      145031578671220972411902703703350719818081913768140567136376722130764515094061994448401143588717332568200491578739901694316646683,
      695244720922963371023260778690249472910121339827511572068602423045769180451083229010319055537081234772378310454974854444632417189),
    (1429143, 407,
      301813440537506538485851658454437357362826325744232049364330993172226562049340263008584340874956147911122516053311350367520205767,
      1426797213599760050058557734243185961626333769096540082055906524199148365285605759797462552894782598647259580764530398487303993760),
    (1465365, 408,
      268619561791212368730210535568183599814746339950754070655193028707320027055709016390065278242778244306619343194900164322177578971,
      631540892481572375102643002209759659497484731359045626765890236796615552596789240344106481851258118215224592083592596179028496612),
    (385980, 411,
      3888402463991205308030011371152740562830900920197811362317862304396329461978707419339974840467726343319745837186251132361354551813,
      6501464439926333831260633203144509206844212735092478471638237647030920957927311362206329391441703814965689845703407428926608671343),
    (21999, 416,
      2256410922176203724310828253135495513040457346163770447471760923794069939227113019032292566348373637925597845044945396141511493175,
      8589513449569922333385022090366232011066183779984155593815244516348281690900940379113556735649876995985582861918280610195881278995),
    (382905, 413,
      4704449201150960136310338558149977901222216157159323692337759621427319163674108513967691467837336112155324973457365917873260482489,
      8914162984122730601538331919091948592972065437394693585580517277467772457417674206748887321130914713275637998935154051438075167450),
    (352311, 414,
      8717440790631774029116822898160905495299722406665730122343224787797215611566476764273168656505767615724900142325663030940595248409,
      25954520711480792384816439582200401256091520995716850309424675489207403326771794956437227477731107913767116843649069910389771655663),
    (353910, 415,
      56113413000148768144291239363429842955166557415266084769019611621215563447694805529058565731978524252454147727804309746229741918219,
      112542502611019140736840780897105990878613209632489298275044104093100062247296163375076854191296666491227164839306395594144565446384),
    (350499, 416,
      105604464623209753254480812871959498463685040865646749167345694524340596733737094590495068873785276804393090043659096184341270471008,
      104290051084555758806936881672984569681440936838857113462543929229375568736053314946401398558343936341061396170707892130321450615145),
    (392589, 417,
      79448294324246313979041233922948934810735924095272196170533055761001415071987847378833475648010061609241664093306815293892968748544,
      443631184564832013781031254706351031516423012226234721411041697819884964112464066677639109925981521360274648481786897528809165990527),
    (375111, 418,
      482416187226954135949664797039984945257843330274871780155957603087609252945900962083206759382547574086567875548644525896999817604724,
      223844850683711184581258190543492252828128248998242214547988764861351619935981335458351580469296624109689872169678967162674354738637),
    (355986, 419,
      624192127564533382989288522891917506219591794163623710747002261995381251948800103684056120462217525886221624737233790733447043329787,
      119052574015883995574410040067943049158456603990810044285073184640271869105300774935508051597986722664052573733008004980815657635919)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 423 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_439_454 (e : ℕ)
    (hel : 439 ≤ e) (heh : e ≤ 454) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (390534, 420,
      1308366798854496097853910590378745896225549995127634879941168138164207513024983367758353814448823569413334004404958097807940162232802,
      1842048612847814103029795286494723784512322853829258203044902724602612976718368985734430051349990504416205807884576831117318559539237),
    (22944, 425,
      3571499857236956035617516282701229669268356312957289872430477732053288317856999035294285198977640979065698678376664267471513563403558,
      6568827231993693651638068913462373161901006190560834128456074378306125373590093987263825498306771012332068678250237796209712171893475),
    (366906, 422,
      6058077634618885110394840388439080461900455563921830846192928628294635071508718151492571807564799462633146792444361740191175961071150,
      6862026157817246833431523963942104098946899171793698901724604067917377161646286419087404610101958756934934762560977089015520030056996),
    (358038, 423,
      5002348316847908743942213570426910817559089566080030951354261819663785568883995695148895829749032260694345404453028151353601008934386,
      6081724279744686568034136422034933868107806155979839932518820497641091091240386115563043915557212176688461473475509442321993549651828),
    (1423266, 422,
      26185815391411269264711202793981862626086255717631159460271794252495365880513242512656791724074682355588161979642703319521832309564451,
      41763333005368528339380805557894923975040127956342272784792238289005935834862392764664464321833482609822129684465509079099546634538657),
    (355209, 425,
      29918546489756269674790172357240682140930904009947536671006756853900395780449818119849009303312950413221403042842319270763131527641467,
      116053425280828905225943620431987513097738776902166247723421289948924201434590925761424057643935487314979435204852740295223367341318638),
    (357435, 426,
      111980444107506338934123167967830759490014086953253873318321914907226873849167503910471387935048778531145103158754604463021135309551181,
      119994280599499689820373618657989085020149000042402929300916539146364460970127894671410983250260912491667433247924142316727315729632984),
    (370020, 427,
      147103877825786035142083417754899054990991274076385362339727028291346203418646605911757820112703056947480568932860652789907439920187942,
      17663870816418274401177195411611086206458323331585105753458124571237623531050910200528564779841936421208871200980036415959697664582319),
    (357618, 428,
      256476448444724693259101921926165489318109130950330844441102104840925095327878326819941030485917141179405812462681313466835795140511035,
      143697552948192591652822702673921877972891579800247088056487676803821549017284856476294119808160526283794421725547172475523917818009995),
    (366120, 429,
      163786633860764197158297575524606085747740524457536603616308269603633462466887225285537344704952824903450628553468785739009274844452700,
      528804455687299352637328847251595915389752473173712683321466822637130633420626327057781120667471185164969979394848018543960191827477350),
    (5725605, 426,
      700980631137175361922040221481242759954724286659037407032364135232505707156903513905217138217745435784760445199677158366511922146154763,
      1332382152005225283321413544926962640522631737955889899448357555816882477591710559674316433597897739989307463144270601367840165627216945),
    (371196, 431,
      934747070650276931823569651409401949345896745152611580605030147759622979212795794108598083490834495601009574121683588707807698040189215,
      4927960176787779595928510507356549735396916270698124115972373436543646354929027868988338553451696496658380498422322717746857990559968606),
    (369900, 432,
      3206246992818244390282484423964589655765525332273394089509748042459817021758785586117801866028126782615239408347468212586838493182362838,
      11224744029809532982213754518377551714833554313631011905630482641162242159103265790653303247775269332969536516212170818668750450223856594),
    (355650, 433,
      8368538146113018013326055130490801603518065720385632741616405224706069697447780805367189524691965468032240353649371493926107120432360868,
      20710851050362441351337817992848348927857375081409875249974871637919175562336471569830259278589047682814272169828818299964095836696351362),
    (1431219, 432,
      23301166080143672086719523411961608197858114165850327019857628180540658907547927105027310443385677391347000553118977199425683390296090119,
      18792008245722278565299033376652513334597558723343507672796748621648617210687664082873469523139484021488786916029155233028687523075245075),
    (1458747, 433,
      29253149775946671952002258844825144218086125333918017399626285208268569040592856992631200808154833304778006494693857763231524523263775358,
      88620037904844859555016122413602361751604490958161940635663663632538953400774058119607307407535379839311226167020612921228375945369749418)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 439 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_455_470 (e : ℕ)
    (hel : 455 ≤ e) (heh : e ≤ 470) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (376428, 436,
      81337453699544200409439722103955276041472169467285337693164132121326234325057994433152297310303470055832149116380347707061691750776566619,
      79417317339863131822253254320660554285279430065865065105982829941095761173805222510054388229367141590009487938495610709669195931611544186),
    (1438095, 435,
      82488102045745545708109209936931706398930352301075366191807296441823207209017426038774786414793834680866570402818326838810785647063273890,
      454369400689857416130503520469140078037531193153203214111980355530747068924369843182016275838661781827927643232630227443545982181298308681),
    (383457, 438,
      525181624594086826076944818077739050792614386123054453494984376778994488571018420327544279496202178358101973177553356967203035685264318391,
      878264284103689263490224731272909537318246515426447908344950806513736622189710689935524509742121266066067738636609269300198554678930912635),
    (360441, 439,
      36146121116542531186326718495953350322149818943075954534457111428811874735354528385613592945612087641313852216837059545207871111424323098,
      219667481573935604831137129861767366342078663486435386086295291094938877933785575842812285788735472856356194601540107097064260136654543324),
    (351885, 440,
      1067749611158061745706596097415462939361464489018616067251995168421540881029659704131040438055098068592899231788391237965113843054972087631,
      3114753703822033676615580879131246867408691647994167287081998340294587317282735627155652338136170733777905265247704354338067263085447118010),
    (1403661, 439,
      2073007185337432212553761720197718765110355755855377168268193885927627443366084273198981484172502743382659990512516165350237130724095869445,
      603460159932810873715648542578409219075572151890884349771876465835633157359915656503878076930353866013664860000456106054744035091800622122),
    (362622, 442,
      7146541646839448173066702688252952167544946682912950435519027957818695747188155316950962368347713116361626637597659649509786067004125388699,
      11930308579529494802009824681533036769489486010398821855704321327414085603556894758146596868180449623210485263637079395159210616009067043106),
    (1418895, 441,
      7703357743418783811444965202481700406008900518590370275391143023889104861764580498500937323537722070532801804071653118432832539454218628336,
      1463234115725543235470943873270057156339005823310741689312306448491851633622701685478416318100103094644649521137762171408848193635152494112),
    (349899, 444,
      3417130044064379043271579605864084397967740461800647926481464947195257557254977774972014004718080344663993381200768380848027607097106824379,
      55164389238437219770785701077339657915609122013752330382989605363769573635490396537216436820305759679357580375885080796629445907688835430815),
    (370875, 445,
      28469114754561886374683094287746849659691748409700721432661585573582657890727232835288513571302130562681649795858762101521206799420837160418,
      131358640471802879037214388219685332505106626944185895795090638644565012870720023051260734105089528941732869078117737199416194188178190271662),
    (366966, 446,
      56873484808312160068515623185942349371406610912717529274479002347052767513440788319267675238234183350901362944792715109319106005368382871098,
      6481810534589769413234860048815856196299893781601698303941954783062407564220476813810446561873033331729312898565902646082938630704261464476),
    (384645, 447,
      256072125727709247395486127608032195686735136868462611840009943990290067589000172730016815249398618753606237767238393274561561397521367390787,
      109367917181424379260618860454978408580814829486964315309763329060552093118921152767637449316190992771369046508508555265476376438153053339184),
    (366975, 448,
      120391308751980313552317675276930053094737505544846447674209725011614092222230264681266366921335102914119422841013075811647666703627303724556,
      404073675866584274566584047653781379682861084619870786926158520591942594734420580836784174742429527408845440795150332400019744601399075627698),
    (356412, 449,
      727341353349870360909372166718536331469317873093796076930648629193872346504246025507799942641274230243102581328224360938039931753487823939700,
      900449173438092526900186343827140199713449418349192531473997981503441676569325370794228681888354959835999025447157421750128010418771793778531),
    (366696, 450,
      1260160557750525321670834353026577792705579371699959468698401764132838068932853738080053298650410965059599031667738247314937385183524180921705,
      85981623477025329806732296459844167792241319175275582006904814252599621953924596959616547239082195179804070734446153877851077555254449477127),
    (1404939, 449,
      3818723679854320066765742261985332433155718791652628186297155690857676856564357421888982465643329153819328572192875071322925921535934078743626,
      2289550385729376863931867179504071272711924933463940508682660124147280847219008053701287483733786645476308553507210389383212258402381135426670)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 455 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_471_486 (e : ℕ)
    (hel : 471 ≤ e) (heh : e ≤ 486) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (363759, 452,
      4199069595907863523268375292771403286897121127159660575897065890442333649073570296648797685393430204082952585872803432243464512089757297021230,
      5818621360289805759336305396640843932220851268783183351528362688639868470741086137654431098130606122904150754648652617343065120982484454816026),
    (24369, 457,
      16147858207888924727853978193958625442176522326586186330248560467570159094902546351398856145024157002207024953317501595168147666491229646230913,
      4824545174655184088603403381664203200907999342869526633331713299310261098474115050133690480000254407804755911017680728079136985556096874904786),
    (367917, 454,
      23999507131658977624275760232516379732018112943676789445090653695889559670372195082304695899390855622174725123997503620090702432128715815869850,
      25824114901238278483831810993383536504724140311853720004783014187049185368701953230047176199329098726331338425251422070168986146266970228712768),
    (371400, 455,
      28557598743078725354877419493952924350119381748622585820520368104140165023603209909412572501360617352222954351757522302377644119187791011901993,
      28150347273975200355305202787496139947553727052162236867588172605266010482113374165648710756709673766374690572771154187978451105142835902770583),
    (352239, 456,
      63058705626327677629108271607295526827771796149533399505776392036079320003789294334147341091948899893064109408537055858200157681082043894284704,
      16986331974966263751330945639079066332068390875328354461776117718203091814220298868587781859967296763304034859653012272246539491898985755695966),
    (368349, 457,
      128677196884881313765633684949065836228829758492301037602812159595438007825552022864816091244805816776815567118735945014334011374985666793797369,
      369318895047724114089352209238799869231664768337825722925247997057278119855474594804021254031035310660960003223587403871244087446627925058986446),
    (350616, 458,
      3549543401249712348163424986924038332017516311805661475962177903722112733112052286174118155178781891743284319349547136628460945707386693063115,
      809647302007818845616611410545435170270056697263013586687466729103219991872570620147432952690258159806500580077901875626019415238898626465786059),
    (376266, 459,
      1024221176041499026275677731300190930174763880855693455624671346178856508723307454721788516693842841632844996389694817854686504931916887989558017,
      472616966131827556872440921528294537666013264369661300537734126843793089248272388365928328612393969458912769830822764106353807354253291828950351),
    (386550, 460,
      2059532426375318905479903654707515932371402180787252714771824378384393214487022211417696588813375654071829256885114623755863080325442664702368803,
      2007875214150423119909908956202752083141056321151261203063554556716083617314193233794763397374517790642192374390578308509624802524351692975015648),
    (5751945, 457,
      1845027296908012844033537561185506855234667676428529755455761793666294413828680083708006740718435265894672334052164162457317079034629816238362101,
      5678308130921513972733220202504952492913826996701542594083809305369109500568479944791572349657195658238218632351235291539923783659504812882953330),
    (1454313, 460,
      6457046503978448263542112222435072449702751523271918678376475546099617885464137612038481501241444537438673809859379402293733288651636544524146496,
      5965507628089778908439988011720952734003991977485560694102863857270874038267715784888096981774755100364485306118698372309269089910673991024006004),
    (358023, 463,
      12445495583154514432108608726128571439393714063790200430737973371365090869128029079856099645918535282117239568525883325913445858256573397766466259,
      25606674490526304593000680488452804485959658726007843996616845069475329512049408374712674169394066172419469786945544714293990778389862882689717126),
    (1465995, 462,
      7457448934889992764555249537803581461180771401682354499341200516335441702315864056829874560675264189283662901495565402396706752573659707733433568,
      2035510992158800239629527445134900284399440115954077589664624284497013249903980423633237113949755596548175590978395420114417324295384189770939152),
    (349752, 465,
      63750302624814271273344867758823311022670912751151426558116257356860926199192694392486906364133401212916987763284339881533606740718640564847588189,
      111888778757952169894620162446661944891630845849448632599963576470097942801579206345632338207916463960172639227837292408670455727547152605548019286),
    (1401570, 464,
      72711641540401642103378411287593369404621039638541037566582955690305056089351220957181868565655051661652267207879439975958535141040812119528384117,
      82822500804820756239732793475105924006717383607812183757325811400294128198433374890390821306729416644477867178046278772896826834284707330931747004),
    (355695, 467,
      12881596385578226831813779520061517882783305821853063456088210007871785066683500750688454250294461078966843776909281481471777692351457946083361230,
      99255885045086114657960618679679679877073228945111917168258656958087200854698304410743744040744446290008134666698221811910092541267310153369979682)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 471 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_487_502 (e : ℕ)
    (hel : 487 ≤ e) (heh : e ≤ 502) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (357639, 468,
      30106916575774286350796737037628239346884925099535382233137192521580661429009906560893944545949233527123263155839177621891782259975574148881813489,
      146691120932829928912640495255804071184193343285813986711790373417943929091481510760351565796013849274946050498709352200219782421313192978255255706),
    (1473945, 467,
      902058958806662598631831078088767720813417786689688858280518567130525048462996920727811936179252175049052614554138928156384433222922564578134543875,
      1580635221410973834450621813444703222388597457269219344592879215636962671447603967862298861740490592101754601999982184884425801501698407790496685386),
    (366021, 470,
      728085729933480562358407617024689561808670149243078270949142179435024706628020518853641034001766056312948367466503547314918444565123025276452502520,
      242964932664502521012097019692817031991349593171322889895139085576477203020945365598159974166093471733425371203643745472191492274182024595023425432),
    (1413897, 469,
      3792719190928574423430313743134158589678398105507633366421768072939463412831397839444043474414747757524942727558722095397795506450661772688204172258,
      6806741739451631575671320180394282026111349392055410722881350070646647591743738266688597836759857513482167822702363494343441255161061470755761263398),
    (372249, 472,
      1655857357633459808170764224032079612950614057244355607798558917984763737311083840759465049274108257263838496215491107844377910915750869236775306178,
      5893682911146890257140093703013485191130057360458751474826479910892366773931338184248893301846199667077988734913454422075833058855211479808945017240),
    (370557, 473,
      7403319962554160092541663074786017601452020771814491376210363608282019302623880700615981247751413515781101336893584860451504711823227396454986725735,
      27581773115675175607442947693873647004351818873729238319299945727371634715259986145695462199827054877047812770587686185205224298408855674282851873539),
    (359445, 474,
      26861999834087734944413295917276838881471984358512488443578913699740396810467455845744910397952084282884398114837913958018839683304553500065303516435,
      61139545993357033200121252334671783959657779425244418872327585897564688142098337002374644202517210593020721893810504282198934771969230186213257493432),
    (359445, 475,
      61139545993357033200121252334671783959657779425244418872327585897564688142098337002374644202517210593020721893810504282198934771969230186213257493432,
      136223741151594189974609890096128654647613641605284104696523871904868632379612099109906197957602985683160478169047695432006265861259054486642230174388),
    (356199, 476,
      131211183178375010871747021942751916305612008524336512682160160784904902680271053570836910643317898108933010903561062544219927999379786801355067651845,
      218952829865937812726533307321006778811256759674001145751844215054256025214275705673984929823035304929008170575713526981267478607938702261363111808578),
    (1484010, 475,
      5356620470361345764842735947569812406314832126414952879152720463337923796512157467987359865506380005640819109603554727516474949064652818951613232801,
      433049149406640573218984733217702677588702753969753045699318415956417836196982630807496773414297134847346781420428459923228661107001545427751970591402),
    (351432, 478,
      185670774034659960964312660468659076711571888177694071619747866863800697443789364658793964137847742720929149309194793338019762215864538853106532060988,
      96577737693026280162650286848425660610406031015268984482203303423078530650875035594708257064787934230774141356532255127610413209613963647324674231564),
    (364053, 479,
      687312811079384864752341530873419246002230530398180862934858329857706698326516698286256210450191002439696541185953816519483970734506214067231015144351,
      673293690070532613139978880739075195210881160292848736150792127955606218993069294685808426019943885172810448124699550635794596421256047360670012770340),
    (358950, 480,
      261043815986365575328099829023422566568367861952520789145160959895905388173149456344905079585925922119387831000636759087102010099186268121418815544632,
      58305516435825762123218765613767371713316780981102440379438661095084115479615973330517648385961067262196937627364859449841689591589497073194086725745),
    (357969, 481,
      957578204212430751892663182230592326063306619040475317114979989504080296262344351952163712076865623308710054464652528513457251064673904161355539625069,
      2544052821291716633440341753969250219228131796068128472971960680205939184977609544233431017717030753903545811965025333766247506429891094398603665015239),
    (1452453, 480,
      6110963153097519583806294484412210278498909245842174257834283875073205638014435439183778601120053612607451226072425455117576785643418499728636524207309,
      15378814795659396071463729210408565852056412316645433141726213881117344935556477186778060075300270485939491076496687711879980799181935928200789292350514),
    (381555, 483,
      14940096270739620607098003100109791840078972417792511544343310915450076792176647695868019386908196535041790238082410170909917991442021418091352659765066,
      2744631320927071831419757336582400237255627338654598760942930835141731203334678093734495333636249445952608774834681595178423236615884461841380924609516)]
  have len : rows.length = 16 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 487 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_503_512 (e : ℕ)
    (hel : 503 ≤ e) (heh : e ≤ 512) (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (1408041, 482,
      21085131438002721933975455175091210582234803626326744654598922945521407777440509267082513038556687861810846692798145851003510208211655849135536914721625,
      66227537988683862553922279947231453873962725486732308704531368941326669263666589086483044564605863695521062230663298089237219289570945674093372115506480),
    (1432491, 483,
      5725516832530475207219247391561751307044186195006314281314565025188729751552503027526973808791792052059702892705297820452929766415545874493395305363658,
      53584303304238432678194186098922333462884160810130876400103968999000444293052956818426447392796938669087852255366430488808194326583629996994547886413978),
    (1452525, 484,
      122895933034670123946359712594518297120374125647901610362785084021588274880630025289869003378295500942630481318754895233058716018502399288055024417766301,
      180723793951154279689690507906119887383154815998481340587842311404702033178511474980554384206822338323006287793763055151530544724352908342698325636280722),
    (372723, 487,
      115510062532762568617713776755829346512199059038790573847641712320295363657360140607945631108813112410080151141369579517644020443414730507456039407555887,
      448964977849493998229277804890163860033421696946004706543071599538137278165227412002126460562033637529755385904561458803344570535899801288100003842927048),
    (363858, 488,
      454587228785268049462372067434273465377977349917236645500821425000276238205184500124226340262123122384264502208606454773785084859408636578408700039303142,
      443594972835424344053597478331923216423238424448447234247063664096673026526995220420764228869138256437553959115660115226256375269124562816633485910866039),
    (1489965, 487,
      524065523349044645647505888214011036341579597334650583894773800953008705219622075307564710836991966355848818364805270336495849910204356535381728924246889,
      1349308338124537450001037717600863914979985773611510190872094817659282876057628512554394972953187329622639303740229567523892049126402702223473705540930846),
    (1407018, 488,
      575075672995951241464588520255220292954216983879645092407233207836539405450598256640466561197398045050691237461213076323058607478394269758755944396994769,
      289370242462158904942181872046063692944406342548232657844118033201075631704844577150071411445698385246294533829260252568607433547662716841152395329280164),
    (5652105, 487,
      1356579617208298915342980686829781579732531049055710035585931545478600544912715078494945375924763590974678544641701217894413575644625277749749784328510487,
      2348186388764172089608434877196628102931905596986000225638225657358747395344652578431037585832836795451840702321009590264560585431843514117228779745938573),
    (389715, 492,
      982660110591400905596819282920547407744570161307364193334884163060871236185206073083250443670199003563907440236686082249981872005703862996331064251020619,
      13593788124413621881938079009776113100327075143882904191493470735715331468695657642918247648851391937617103236254379221723741764242882443155945380471817994),
    (1407855, 491,
      16474678515758378839481954760825527436819020876793163445910165474264549662340870457508502045221708951239329381268958612200687100952475666540456799612864012,
      5049812885598679809751080591094554160213335621435279858853295302554121131922326889215440904927164034310978194656748555525322506102623385472347539860530253)]
  have len : rows.length = 10 := rfl
  obtain ⟨p,hp0,hp1,hp2,hp3,hpp,hr⟩ :=
    proth_block 503 rows (by decide +kernel) e hel (by rw [len]; omega)
  exact ⟨p,hp0,hp1,hp2.trans hlo,hhi.trans_le hp3,hpp,hr⟩

private theorem all_pairs (e : ℕ) (hel : 3 ≤ e) (heh : e ≤ 512)
    (B : ℕ) (hlo : 3*(1 <<< e) < B) (hhi : B < 4*(1 <<< e)) :
    ∃ p : ℕ, 3 < p ∧ (1 <<< e) < p ∧ 2*p < B ∧ B < 3*p ∧
      p.Prime ∧ ((2*p-1).Prime ∨ (2*p+1).Prime) := by
  by_cases he : e ≤ 18
  · exact windows_3_18 e (by omega) he B hlo hhi
  by_cases he : e ≤ 21
  · exact windows_19_21 e (by omega) he B hlo hhi
  by_cases he : e ≤ 22
  · exact windows_22_22 e (by omega) he B hlo hhi
  by_cases he : e ≤ 38
  · exact windows_23_38 e (by omega) he B hlo hhi
  by_cases he : e ≤ 54
  · exact windows_39_54 e (by omega) he B hlo hhi
  by_cases he : e ≤ 70
  · exact windows_55_70 e (by omega) he B hlo hhi
  by_cases he : e ≤ 86
  · exact windows_71_86 e (by omega) he B hlo hhi
  by_cases he : e ≤ 102
  · exact windows_87_102 e (by omega) he B hlo hhi
  by_cases he : e ≤ 118
  · exact windows_103_118 e (by omega) he B hlo hhi
  by_cases he : e ≤ 134
  · exact windows_119_134 e (by omega) he B hlo hhi
  by_cases he : e ≤ 150
  · exact windows_135_150 e (by omega) he B hlo hhi
  by_cases he : e ≤ 166
  · exact windows_151_166 e (by omega) he B hlo hhi
  by_cases he : e ≤ 182
  · exact windows_167_182 e (by omega) he B hlo hhi
  by_cases he : e ≤ 198
  · exact windows_183_198 e (by omega) he B hlo hhi
  by_cases he : e ≤ 214
  · exact windows_199_214 e (by omega) he B hlo hhi
  by_cases he : e ≤ 230
  · exact windows_215_230 e (by omega) he B hlo hhi
  by_cases he : e ≤ 246
  · exact windows_231_246 e (by omega) he B hlo hhi
  by_cases he : e ≤ 262
  · exact windows_247_262 e (by omega) he B hlo hhi
  by_cases he : e ≤ 278
  · exact windows_263_278 e (by omega) he B hlo hhi
  by_cases he : e ≤ 294
  · exact windows_279_294 e (by omega) he B hlo hhi
  by_cases he : e ≤ 310
  · exact windows_295_310 e (by omega) he B hlo hhi
  by_cases he : e ≤ 326
  · exact windows_311_326 e (by omega) he B hlo hhi
  by_cases he : e ≤ 342
  · exact windows_327_342 e (by omega) he B hlo hhi
  by_cases he : e ≤ 358
  · exact windows_343_358 e (by omega) he B hlo hhi
  by_cases he : e ≤ 374
  · exact windows_359_374 e (by omega) he B hlo hhi
  by_cases he : e ≤ 390
  · exact windows_375_390 e (by omega) he B hlo hhi
  by_cases he : e ≤ 406
  · exact windows_391_406 e (by omega) he B hlo hhi
  by_cases he : e ≤ 422
  · exact windows_407_422 e (by omega) he B hlo hhi
  by_cases he : e ≤ 438
  · exact windows_423_438 e (by omega) he B hlo hhi
  by_cases he : e ≤ 454
  · exact windows_439_454 e (by omega) he B hlo hhi
  by_cases he : e ≤ 470
  · exact windows_455_470 e (by omega) he B hlo hhi
  by_cases he : e ≤ 486
  · exact windows_471_486 e (by omega) he B hlo hhi
  by_cases he : e ≤ 502
  · exact windows_487_502 e (by omega) he B hlo hhi
  exact windows_503_512 e (by omega) heh B hlo hhi


private theorem denominator_eq {q : ℕ} (hq : 0 < q)
    (R : Finset ℕ) (hR : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1 - 4/(3*(q:ℝ))) :
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L = 3*q*L := by
  let L := R.lcm id
  have hsums : (∑ d ∈ R, ((3*q*L/d : ℕ) : ℝ)) =
      (3*(q:ℝ)*L) * ∑ d ∈ R, 1/(d:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdvd : d ∣ 3*q*L :=
      (Finset.dvd_lcm hd : d ∣ L).trans (dvd_mul_left _ _)
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (hR d hd).ne'
    rw [Nat.cast_div hdvd hd0]
    push_cast
    ring
  change (∑ d ∈ R, 3*q*L/d) + 4*L = 3*q*L
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [hsums, hs]
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  ring


/-- The remaining even exponents in the upper window. -/
def H1 : Prop :=
  ∀ e : ℕ, 512 < e → Even e → let q := 2^e
    ∀ B : ℕ, 3*q < B → B < 4*q →
    (∀ p, 3 < p → q < p → 2*p < B → B < 3*p → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R → (∀ d ∈ R, d ≤ B) →
    (∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

/-- The remaining odd exponents in the upper window. -/
def H2 : Prop :=
  ∀ e : ℕ, 512 < e → Odd e → let q := 2^e
    ∀ B : ℕ, 3*q < B → B < 4*q →
    (∀ p, 3 < p → q < p → 2*p < B → B < 3*p → p.Prime →
      ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R → (∀ d ∈ R, d ≤ B) →
    (∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    let L := R.lcm id
    (∑ d ∈ R, 3*q*L/d) + 4*L ≠ 3*q*L

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1.H2 := by
  intro heven hodd e he
  dsimp only
  intro R hR hlo hhi hreach hsmall hdense
  let q : ℕ := 2^e
  have hq : 2 ≤ q := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ e by omega)
  obtain ⟨b, hb, hb3⟩ := hreach
  obtain ⟨B, hBR, hmax⟩ := Finset.exists_max_image R id ⟨b,hb⟩
  have hb3' : 3*q < B := hb3.trans_le (hmax b hb)
  have hb4 : B < 4*q := (hR B hBR).2.1
  have takes_pair (hw : ∃ p : ℕ, 3 < p ∧ q < p ∧ 2*p < B ∧ B < 3*p ∧ p.Prime ∧
      ((2*p-1).Prime ∨ (2*p+1).Prime)) :
      ∑ d ∈ R, 1 / (d : ℝ) ≠ 1 - 4 / (3 * (q : ℝ)) := by
    obtain ⟨p,hp0,hp1,hp2,hp3,hp,hn⟩ := hw
    exact obstruction hq hp0 hp1 hp2 hp3 hb3' hp hn R hR hBR hmax hsmall hdense
  by_cases hlow : e ≤ 512
  · by_cases he_small : e < 3
    · interval_cases e
      · obtain ⟨d, hd, hle⟩ := hsmall 5 hhi (by norm_num) (by norm_num)
        have hu := (hR d hd).2.1
        norm_num at hle hu
        omega
      · obtain ⟨d, hd, hle⟩ := hsmall 7 hlo (by norm_num) (by norm_num)
        have hu := (hR d hd).2.1
        norm_num at hle hu
        omega
    · apply takes_pair
      have key := all_pairs e (by omega) hlow B
      simp only [Nat.shiftLeft_eq, one_mul] at key
      exact key hb3' hb4
  · by_cases hw : ∃ p : ℕ, 3 < p ∧ q < p ∧ 2*p < B ∧ B < 3*p ∧ p.Prime ∧
        ((2*p-1).Prime ∨ (2*p+1).Prime)
    · exact takes_pair hw
    have hm : ∀ p, 3 < p → q < p → 2*p < B → B < 3*p → p.Prime →
        ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime := by
      intro p hp0 hp1 hp2 hp3 hp
      exact ⟨fun h => hw ⟨p,hp0,hp1,hp2,hp3,hp,Or.inl h⟩,
        fun h => hw ⟨p,hp0,hp1,hp2,hp3,hp,Or.inr h⟩⟩
    intro hs
    have heq := denominator_eq (q := q) (by omega) R
      (fun d hd => (by have := (hR d hd).1; omega)) hs
    rcases Nat.even_or_odd e with ha | ha
    · exact heven e (by omega) ha B hb3' hb4 hm R hR hlo hhi hBR hmax hsmall hdense heq
    · exact hodd e (by omega) ha B hb3' hb4 hm R hR hlo hhi hBR hmax hsmall hdense heq


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1_H2_R1
