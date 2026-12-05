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

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1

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
  let q := 1 <<< ((2*index+1))
  let low := candidate row.1
  let high := candidate row.2
  decide (2*low ≤ 2*q ∧ 2*high < 3*low ∧ 4*q ≤ 3*high) &&
    verifyPair row.1 && verifyPair row.2

private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate × Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hi : first ≤ i) (hi' : i < first + rows.length) (B : ℕ)
    (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) :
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

private theorem prime_mem_of_dvd_power_product {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (ℕ × ℕ)), (∀ t ∈ fs, t.1.Prime) →
      q ∣ (fs.map fun t => t.1 ^ t.2).prod → ∃ t ∈ fs, q = t.1 := by
  intro fs
  induction fs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Nat.dvd_one]
      exact fun _ h => False.elim (hq.ne_one h)
  | cons t fs ih =>
      intro hfs hdiv
      simp only [List.map_cons, List.prod_cons, hq.dvd_mul] at hdiv
      rcases hdiv with h | h
      · exact ⟨t, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq
          (hfs t List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h)⟩
      · obtain ⟨u, hu, hqu⟩ := ih (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) h
        exact ⟨u, List.mem_cons_of_mem _ hu, hqu⟩

private theorem powMod_correct (p : ℕ) :
    let step (_ : ℕ) (go : ℕ → ℕ → ℕ → ℕ) (v x n : ℕ) :=
      go (if n % 2 = 1 then v * x % p else v) (x * x % p) (n / 2)
    ∀ fuel v x n : ℕ, n < 2 ^ fuel →
      Nat.rec (fun v _ _ => v % p) step fuel v x n = v * x ^ n % p := by
  dsimp only
  intro fuel
  induction fuel with
  | zero =>
    intro v x n hn
    have : n = 0 := by simpa using hn
    simp [this]
  | succ fuel ih =>
    intro v x n hn
    have hf : n / 2 < 2 ^ fuel := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hn
    simp only [ih _ _ _ hf]
    have hpow : (x*x) ^ (n/2) ≡ ((x*x)%p) ^ (n/2) [MOD p] :=
      (Nat.mod_modEq _ _).symm.pow _
    have hn' : n % 2 + 2 * (n / 2) = n := Nat.mod_add_div _ _
    by_cases hb : n % 2 = 1
    · rw [if_pos hb]
      have hmod := (Nat.mod_modEq (v*x) p).mul hpow.symm
      refine hmod.trans ?_
      rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2*(n/2)+1=n by omega]
    · rw [if_neg hb]
      have hmod := (Nat.ModEq.refl v).mul hpow.symm
      refine hmod.trans ?_
      rw [← sq, ← pow_mul, show 2*(n/2)=n by omega]

set_option maxRecDepth 2048 in
private theorem lucas_check {p a fuel : ℕ} (fs : List (ℕ × ℕ)) :
    let step (_ : ℕ) (go : ℕ → ℕ → ℕ → ℕ) (v x n : ℕ) :=
      go (if n % 2 = 1 then v * x % p else v) (x * x % p) (n / 2)
    let powMod : ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun v _ _ => v % p) step fuel 1 a
    (fs.map fun t => t.1 ^ t.2).prod = p - 1 →
    (∀ t ∈ fs, t.1.Prime) → p - 1 < 2^fuel →
    powMod (p - 1) = 1 % p →
    (fs.all fun t => powMod ((p - 1) / t.1) != 1 % p) = true →
    p.Prime := by
  dsimp only
  intro hprod hpr hf hpow hfs
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp,
      ZMod.natCast_eq_natCast_iff']
    simpa only [powMod_correct p fuel 1 a (p-1) hf, one_mul] using hpow
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨t, ht, rfl⟩ := prime_mem_of_dvd_power_product hq fs hpr hdvd
    have hh := List.all_eq_true.mp hfs t ht
    have hft : (p - 1) / t.1 < 2 ^ fuel := (Nat.div_le_self ..).trans_lt hf
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp,
      ne_eq, ZMod.natCast_eq_natCast_iff']
    simpa only [powMod_correct p fuel 1 a ((p-1)/t.1) hft, one_mul,
      bne_iff_ne] using hh

private theorem window_5 (B : ℕ) (hlo : 65 ≤ B) (hhi : B < 128) :
    ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  if h : B ≤ 92 then
    exact ⟨31, (show primeNeighbor 31 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩), by omega, by omega⟩
  else if h' : B ≤ 122 then
    exact ⟨41, (show primeNeighbor 41 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩), by omega, by omega⟩
  else
    exact ⟨53, (show primeNeighbor 53 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩), by omega, by omega⟩

set_option maxRecDepth 4096 in
private theorem window_33 (B : ℕ) (hB : 2*(1 <<< ((2*16+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*16+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  have hp : (8514437917 : ℕ).Prime := by
    refine lucas_check (a := 2) (fuel := 36) [(2,2), (3,1), (53,1), (233,1), (57457,1)]
      (by decide +kernel) ?_ (by decide) (by decide +kernel) (by decide +kernel)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hr : (17028875833 : ℕ).Prime := by
    refine lucas_check (a := 10) (fuel := 36) [(2,3), (3,1), (53,1), (233,1), (57457,1)]
      (by decide +kernel) ?_ (by decide) (by decide +kernel) (by decide +kernel)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have lower : primeNeighbor 8514437917 :=
    ⟨by decide, hp, Or.inl (show (17028875833:ℕ).Prime from hr)⟩
  have upper : primeNeighbor 12771655681 :=
    verifyPair_sound (3045, 21,
      12569686217,
      5485000738) (by decide +kernel)
  exact cover_windows lower upper (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_9 (B : ℕ) (hB : 2*(1 <<< ((2*4+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*4+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 491 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 683 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_11 (B : ℕ) (hB : 2*(1 <<< ((2*5+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*5+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 1867 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 2741 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_13 (B : ℕ) (hB : 2*(1 <<< ((2*6+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*6+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 7369 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 11047 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_15 (B : ℕ) (hB : 2*(1 <<< ((2*7+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*7+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 29201 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 43691 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_17 (B : ℕ) (hB : 2*(1 <<< ((2*8+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*8+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 116579 from ⟨by decide, by norm_num, Or.inr (by norm_num)⟩)
    (show primeNeighbor 174859 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_19 (B : ℕ) (hB : 2*(1 <<< ((2*9+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*9+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 497671 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 746497 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_21 (B : ℕ) (hB : 2*(1 <<< ((2*10+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*10+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 2048017 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 3072001 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
private theorem window_23 (B : ℕ) (hB : 2*(1 <<< ((2*11+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*11+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  exact cover_windows (show primeNeighbor 7716889 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (show primeNeighbor 11575297 from ⟨by decide, by norm_num, Or.inl (by norm_num)⟩)
    (by decide) (by decide) (by decide) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_12_15 (i : ℕ) (hi : 12 ≤ i) (hi' : i ≤ 15)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((975, 14,
      30208921,
      62819222),
     (1401, 14,
      5236368,
      56499279)),
    ((1995, 15,
      97012767,
      160946199),
     (2871, 15,
      175405730,
      99464975)),
    ((8001, 15,
      72504171,
      160107710),
     (375, 20,
      228383098,
      682289494)),
    ((4095, 18,
      1961488829,
      2948152962),
     (5625, 18,
      771229592,
      3914662928))]
  have len : rows.length = 4 := rfl
  exact verifyBlock_sound 12 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


private theorem windows_16_16 (i : ℕ) (hi : 16 ≤ i) (hi' : i ≤ 16)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  have h : i = 16 := by omega
  subst i
  exact window_33 B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_17_24 (i : ℕ) (hi : 17 ≤ i) (hi' : i ≤ 24)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1953, 23,
      12175749719,
      29118666572),
     (717, 25,
      47608259652,
      46064538611)),
    ((1989, 25,
      110637033046,
      51677877588),
     (22221, 22,
      50275241713,
      54444002135)),
    ((15114, 24,
      266882488594,
      38401425397),
     (22173, 24,
      31235730521,
      1128783644927)),
    ((14970, 26,
      852819143679,
      298069573850),
     (22257, 26,
      1551904213208,
      4989925650571)),
    ((15093, 28,
      4730235850295,
      5660124337134),
     (22563, 28,
      4899415910738,
      5869211163848)),
    ((14631, 30,
      8289421818063,
      24667395783207),
     (21882, 30,
      13131145010480,
      2093721673198)),
    ((14589, 32,
      115881961889603,
      226683226562654),
     (21879, 32,
      34915994262762,
      56153181554330)),
    ((14787, 34,
      71223969790070,
      3704798330146),
     (22032, 34,
      213618231338475,
      1395177008210116))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 17 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_25_32 (i : ℕ) (hi : 25 ≤ i) (hi' : i ≤ 32)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((14988, 36,
      102123849882665,
      3544383799961290),
     (21900, 36,
      2342768544297378,
      1372466319671682)),
    ((14946, 38,
      5526658555285864,
      10099194860380857),
     (21981, 38,
      8715654664023763,
      10372670652529170)),
    ((15390, 40,
      9283336290205262,
      49646702889232949),
     (22458, 40,
      47286131070771065,
      31650810384607687)),
    ((256425, 38,
      40437377883320211,
      250052374351718184),
     (23991, 42,
      8885544366122402,
      340836475499964663)),
    ((15915, 44,
      555795390496689380,
      362045156549500860),
     (22173, 44,
      106577618644040258,
      330978591425210358)),
    ((15045, 46,
      1704957603243822527,
      3332727796661486125),
     (22257, 46,
      65158016917946208,
      2270174529729784188)),
    ((15318, 48,
      749684207970539967,
      1205664868528579087),
     (22029, 48,
      8527952542917127414,
      13273001229537344316)),
    ((15225, 50,
      3400334003244916498,
      28851027322140003520),
     (21891, 50,
      20952892870504466447,
      82701992802182740020))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 25 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_33_40 (i : ℕ) (hi : 33 ≤ i) (hi' : i ≤ 40)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((244833, 48,
      120840432722003984947,
      140246252557613952225),
     (22953, 52,
      200237362714500985572,
      276600768905589012987)),
    ((15801, 54,
      455543840296783220154,
      318606909622798786092),
     (22845, 54,
      374362383097723982419,
      1247149598568511267869)),
    ((233880, 52,
      631813375104037245845,
      1041979003938797776160),
     (21903, 56,
      1756189486978285365242,
      2756474817340781417141)),
    ((241767, 54,
      6905659799097505255484,
      14281627033434522851161),
     (22620, 58,
      7750352712083641936866,
      7616483342177621430780)),
    ((246573, 56,
      8880116196418650403328,
      27588264387940013094410),
     (22953, 60,
      34473134955954070778234,
      29565106234896569946965)),
    ((15561, 62,
      72163963706373156774709,
      173169420363465881322563),
     (21921, 62,
      103347227756387569041488,
      24223914610362287457764)),
    ((16320, 64,
      77842583004818098713600,
      792360317625576294517142),
     (22719, 64,
      553180328950455775042986,
      1611541938839474771144646)),
    ((15015, 66,
      900664824542163308512894,
      4170523571859237791336966),
     (22365, 66,
      1703419885659141047009805,
      4799820753297909217633826))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 33 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_41_48 (i : ℕ) (hi : 41 ≤ i) (hi' : i ≤ 48)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((16185, 68,
      6065313060823024448033681,
      6453113093604798387001716),
     (22965, 68,
      11898447879731629091033115,
      11838752418659675210639013)),
    ((15330, 70,
      12146072372125928012352594,
      67161309692366157474989),
     (21885, 70,
      42294729898777744179819242,
      96069617573204283693091076)),
    ((16380, 72,
      114551855160750996996298939,
      222344604682208441799303628),
     (23088, 72,
      60356174463889165779398016,
      249915051848466737684749499)),
    ((250635, 70,
      89352579412896654147031321,
      266223715828067563916910336),
     (23286, 74,
      298154984083543342206269301,
      743757736749707266111846720)),
    ((14883, 76,
      460063591558029615614787930,
      587352118980589478607146185),
     (350520, 72,
      680986009942385238722342956,
      4173173253066770084361112561)),
    ((14886, 78,
      4333796594028757145566852551,
      4713028128997257723035831685),
     (353316, 74,
      9140537920424497916484503986,
      21509606035975372774206443138)),
    ((14733, 80,
      21038346344155969526918072089,
      63354990505844720320980743593),
     (22059, 80,
      52560077405676036522599020475,
      12460028050948210223606729334)),
    ((237111, 78,
      19303608481187303885067219727,
      227704695136241912216223874372),
     (21996, 82,
      168028077711998017430136597099,
      264533427991652162161758963771))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 41 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_49_56 (i : ℕ) (hi : 49 ≤ i) (hi' : i ≤ 56)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((235365, 80,
      404402827292401738288772308486,
      877322064340163679951673595257),
     (21954, 84,
      323770858227361833044032938175,
      862869832970435109268856463753)),
    ((1032045, 80,
      1797669576397797463791561105861,
      1249902889068577399860922544462),
     (24180, 86,
      2479702322274075777323150732899,
      2284533467615364248180138343658)),
    ((240534, 84,
      3557285874212908893976439924183,
      7428164463596254978503289823849),
     (350193, 84,
      7821497269089126002849340301519,
      7576605943397834835242257536507)),
    ((1039929, 84,
      11301143784122629140480389527956,
      43655140867420483214683512632814),
     (24357, 90,
      51411869113171179675842593273838,
      98248754543627940933480031937088)),
    ((15603, 92,
      126929400327091821361405946400539,
      162443947013617119776180401066005),
     (23259, 92,
      141167557653560657884784678456475,
      196700107165225565384820474877001)),
    ((15696, 94,
      117383848640546003039423620946757,
      481461768299937128729220059499028),
     (21876, 94,
      463508301690528025612729831100170,
      681325134826895168884282558389980)),
    ((257850, 92,
      855684683006301848690352037436651,
      2826497036104018024863385315697375),
     (23823, 96,
      3678217834161124445728642608333592,
      6719019657301464714471174324231008)),
    ((16095, 98,
      8232251217483921067594162173055054,
      1598451947718579242903207758051331),
     (352746, 94,
      2502596448581489154403007848045488,
      23109789681415268287484628687790113))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 49 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_57_64 (i : ℕ) (hi : 57 ≤ i) (hi' : i ≤ 64)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((16254, 100,
      3291435602411548816825060611781962,
      20020698171615634231112022375598150),
     (22740, 100,
      14939701923756616296106052454541673,
      76939294791112855108777549332982430)),
    ((241935, 98,
      120759628014329736801375407930058568,
      30501211986212473290274202886754759),
     (22560, 102,
      191729941445479113589707559424096695,
      309066463914164623830356966074771558)),
    ((15864, 104,
      69700359614158083109793057471819577,
      262153179795030944260625815855868365),
     (354099, 100,
      883486332146493409274017104502652323,
      1722284168984953852913026994140958917)),
    ((15225, 106,
      958742841326265058057979810108639686,
      3546352353342660715855159207786484711),
     (22296, 106,
      3033545605110250621630805779212360558,
      2173402267295697528162507033185296463)),
    ((15978, 108,
      2986276067705332814772925038012393140,
      7227590308937572431636200150746472575),
     (23409, 108,
      10997339351800693755079354590706911455,
      2686509361191209237584801683892437508)),
    ((241131, 106,
      26413241801118970689685124630012137253,
      42214903566876912878493483251944232290),
     (22461, 110,
      28030106094426806115132844289791587575,
      105356330433228305701597365027451496658)),
    ((15150, 112,
      17723504924291080788576015213831104207,
      300502845116483370027868322507550700296),
     (349929, 108,
      91802196238034646205528723277461428545,
      299926377813664955948231158670604813162)),
    ((261741, 110,
      589485073214238441812048872418445433294,
      984552319735451627095943927843584945367),
     (24402, 114,
      156493458474485844696932633894638188196,
      385980740618867124084859712308284881152))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 57 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_65_72 (i : ℕ) (hi : 65 ≤ i) (hi' : i ≤ 72)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1034187, 110,
      306723983045798060291433721535304558177,
      3638067862529481231996249727274058685609),
     (24078, 116,
      1888985438825515651388944062963839898822,
      112071311229414703284286295560855334079)),
    ((243366, 114,
      683737887906244674076213030044671352633,
      10066169129013895102782777204101130620338),
     (22611, 118,
      9362435822975869141622089891959586796669,
      20216155410714631761215821732005499379742)),
    ((240723, 116,
      22488677135988641868589595471823547998437,
      11029464353373975727718771875108808867253),
     (358503, 116,
      10522158612210418430140428044221533129439,
      103659391948776670211408800933471805831400)),
    ((15366, 122,
      66311538173987737459581574193212620026698,
      202689773525132024415259347026515530978496),
     (350430, 118,
      34892945597806069464107339544629867045523,
      215407731267704866855775556057642279004335)),
    ((233583, 120,
      68838890170290216076781508222890622490377,
      780044838747697639839772462904273117695098),
     (349539, 120,
      411869906518841343109163752503454230484118,
      631091746394397893474301992191576409895487)),
    ((14811, 126,
      271791285847713765027139387463123713710714,
      4065550184627298608295059578616034717104987),
     (350340, 122,
      2698555995271073517224152481807267386314078,
      4573048127293498128617937243144725655174849)),
    ((16020, 128,
      8052308966914108489777791366942596651884790,
      6837575062926327124933754543632664894301381),
     (351375, 124,
      9567359246189562627734983980880032530330464,
      10372016450424290133072252173185899977073912)),
    ((241206, 126,
      16814274762114131377587263169823472372882912,
      77816572562147162151169590342356607986229971),
     (360222, 126,
      12322595930428138685134540630616007503409597,
      5207161606003395939821987714398865115722231))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 65 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_73_80 (i : ℕ) (hi : 73 ≤ i) (hi' : i ≤ 80)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((235389, 128,
      103248578695589542567908196471831942457708627,
      254387824992629220358159765480716505075826587),
     (352203, 128,
      57131722874976008620103022037977536031932123,
      129962640782006494043854238968670995987054673)),
    ((15090, 134,
      599178510612575104142498060737558503728262555,
      30967992759731467890426856254696711850542943),
     (351912, 130,
      858236501005702781579573893735734370094541253,
      1177576418109557887009877780418499567355824981)),
    ((15075, 136,
      2293296977953529741778430012898920287798216165,
      3095561319048743853586391252303826443219678074),
     (350874, 132,
      2471064832305843740811028818495290363650487547,
      3655653428547338754843775653662446997198402516)),
    ((15525, 138,
      8018064002380071403918314456932874319732545268,
      15287787960344162383248007076348760338795218497),
     (21930, 138,
      3565233813668104029511873259049930422760869711,
      9387857116407739440044870761224425556932371738)),
    ((245058, 136,
      4631687714119683562971436254780497382794945244,
      78525271879307975199208466183827292970187727774),
     (22974, 140,
      15671388716699275589192274134109415919803800216,
      36751879154894804554868976764058620814509621899)),
    ((241347, 138,
      20443857634327543309641630388895610999553065236,
      219711883715271052981045107071218857858395018701),
     (350571, 138,
      96429620121153404955148790815403856173604236026,
      392171053882163569532537100438012052690413227118)),
    ((16200, 144,
      250095435333723931494966376700562281474906896289,
      515210827146765571213289696486631420633412700222),
     (352398, 140,
      436454950823252947799076971534556225537708221031,
      677173172726866800821595832686459758473784886254)),
    ((237771, 142,
      1826988180428005880227790427839972819840390139566,
      3340379386045203381855777766542292347707163418799),
     (350091, 142,
      3525042155141865542266115130796175727223068568802,
      2077337066741161989410261818901756914621413913978))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 73 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_81_88 (i : ℕ) (hi : 81 ≤ i) (hi' : i ≤ 88)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((14928, 148,
      3100370372647589012976663161391984044132712944144,
      13342160111641927064143465610536170359243671615472),
     (353784, 144,
      1872347872297154354246153300355680526119343249294,
      21465614923871696850665241608429901996969617626492)),
    ((256536, 146,
      2779853151651393257993322441665861804870635455802,
      2946896001505581480891474669262702043077250471259),
     (22275, 150,
      62522079575073936442599194425710428806237118019735,
      109350884473714020486123028679354291313745614056453)),
    ((234264, 148,
      21572788411745292541539435612253638368791644829549,
      171725400739300917067222352792129558996018876526343),
     (351390, 148,
      39279934411494365640224908056074666147571747904445,
      489071169598557372728886996589258218709874604967860)),
    ((259251, 150,
      133818163041815830577349007443737556291768915339495,
      1062060993097974293962129418602830888646960414231458),
     (24147, 154,
      559825684752534666641090346671925916272610408420391,
      1177884475269794579080252461224211100556038559901892)),
    ((16374, 156,
      2870386048544445906147853231960128024207982630433277,
      2821434541634679826476686437079794247101990078439525),
     (22695, 156,
      1561913864639799597582705254424667418022210257148287,
      2046703902635414238715039473131948876911727467032589)),
    ((252171, 154,
      3721574796026963897306984825276726219155050315087266,
      22830943814520865212756613293732053879541740376929083),
     (23346, 158,
      9608365014743967606174360132197526087924114846768859,
      15956435384814113468826088636193896764615229742984186)),
    ((239724, 156,
      7872007531293462419147631900686506000381414283056071,
      84214179821819263702359479401653896367638226575544320),
     (22200, 160,
      38048046695983331360272538750552399775802800488328767,
      103279272743075740819861356511892073022889659276264605)),
    ((243096, 158,
      83594130977273266796780753307754669172075808224523038,
      193933213978377428348434819591112871636125830514190158),
     (353766, 158,
      194785270145524823032255289280588319488692445183270120,
      267377766783205270837826754884307239923594483029858815))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 81 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_89_96 (i : ℕ) (hi : 89 ≤ i) (hi' : i ≤ 96)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((15048, 164,
      128294383281356488659161081470417094697395431952015566,
      1309854528163696725998956764479618114820818010808424336),
     (351948, 160,
      583723740802723721264158084675658317840003959928063045,
      759363371410586689331891382468082143531449305629247548)),
    ((247737, 162,
      1037718127482668285676828642023085308274197166196985254,
      3925037011552845400371217091198090056013973977857628667),
     (353382, 162,
      1983514386624700475166628824436542041395805404708462309,
      5586642711547432722767794283805036923536828982595683841)),
    ((240360, 164,
      5738463964576831837783349588177389486100146122720869009,
      12822903982328927408979447950521301959074427166957163807),
     (350460, 164,
      10948750676369900952691375711528395665631600187708394844,
      10276906995713792781697730275107518640322535834505302435)),
    ((236310, 166,
      18119544366482893406785715993014138023568158094750101595,
      20993706787966331225531979384092723493604389867976512139),
     (21891, 170,
      18397781202368306180651892492929715548720776821477912462,
      27994882351077124435543111091694358686811239746149586808)),
    ((242253, 168,
      126300475760588467931005680188893366723698964339892014452,
      45738941760903552831340638106830583755515503676662323463),
     (356259, 168,
      188137270549585025625139323177219967707096792381357804778,
      233836381077826890496791800102951876294281274073235138403)),
    ((240780, 170,
      110158614508458211593015938905586061335481858817423464578,
      296924963831363765486887842525442720552221515861922969207),
     (355146, 170,
      932240870612099544536576243534638865260789920018936241803,
      137902319936610357721635209458212024044740664102710744326)),
    ((248790, 172,
      2617944090884486795805539893749424868328992862916413674473,
      325885467959792091457971222509096850749369929550065357481),
     (351255, 172,
      650233215649612914512941599548346102573484488205041201513,
      5228024214375554890976081081441972611666838039883412915235)),
    ((244860, 174,
      909284011902743347967044254556514332986092090788626442446,
      22698170914780004954775687674180727025506097146032789581648),
     (357090, 174,
      2580001299137022911868458314684592421686510199919678471784,
      1081785025597198566308963662975840367596435669254311829963))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 89 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_97_104 (i : ℕ) (hi : 97 ≤ i) (hi' : i ≤ 104)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((944007, 174,
      26603377881980846256928140258210594946641731577019767675287,
      75218828152999169816409908595659491111456394967323916756493),
     (352599, 176,
      30571702424942723752929451338849309174436680549087077346603,
      81967757955442409185608621027337384378116652536175387337956)),
    ((15810, 182,
      63250033667203600413750887215337218832614744711292300229682,
      360433866290945909576140272919524667566550274514520847088821),
     (354636, 178,
      260352197400463362137128466269974250910333138775580230054711,
      51862144928226185798416081959237878033449942067549652375000)),
    ((240975, 180,
      460764380362213217629990899064839857317538230354346022316230,
      601128701497944568917461841118960324813616820990747391951632),
     (350403, 180,
      226441029332171531531261118289362742538560390929185277613553,
      1341382340958932501771238320119588499021109666384406678736492)),
    ((15450, 186,
      290663550897523866165612991377275650782611283182590155227229,
      1375410983718434741344631054455522461258126828895279344212879),
     (358887, 182,
      3419433720503879256737016132263003479412000127187800630500372,
      3230277880699458874447264671834706417309811526239513151863106)),
    ((235719, 184,
      3856252852856613122817326510729987892404609003903726159411010,
      6213365999041558041838007793007874893614898304196537196697040),
     (349743, 184,
      3282374891410934913508964753475608607813158557539460823542177,
      20670751526972011570167594726738496984396844959952319736165826)),
    ((15717, 190,
      37247244899149640333328510916783251555062602896042140096252585,
      73721539782475979350701474927590490600000563029257476736653737),
     (23367, 190,
      46425441238902155112092571399360073946437414566970312251232034,
      63883913283106041596176163501245850965995264082881949426082000)),
    ((14715, 192,
      47731707835304851932862266419441910687004961661528359975845915,
      148494640537381494148477037993097543692834178498284185566223975),
     (349713, 188,
      209727478759068806062165528908268049695502119289093821320341371,
      532214478005149977555432796079713324503059775422814452187206483)),
    ((244911, 190,
      346208839036874908743814570833544835722755402135641307579436681,
      1087141180253318749085310214181716625164137283055860196268184517),
     (360642, 190,
      641735532802655180322586250824973017758677153409525728397491899,
      1706680199877822127853554294631761574639985524065006831025313435))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 97 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_105_112 (i : ℕ) (hi : 105 ≤ i) (hi' : i ≤ 112)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1033077, 190,
      2606464134687590149918317739840135106683160951569286066851668128,
      3529288134762290314387052096235528658593644888074251658844992178),
     (23853, 196,
      1866312055216816053861225808661838210954322265106552220484455947,
      6404663483545712704024978444272155384173039992563632540384486127)),
    ((15471, 198,
      2510190198273746576124704817037966565859695509957577361457970687,
      5226317338686767388478803472235048158662145608431526222382146888),
     (349857, 194,
      14878238240912913466897312620900004612834545718726790274968954348,
      30300583662554946629253796207404316967828527000618908454922827632)),
    ((237630, 196,
      47358684517909765735158781519544649959837700692539607649059475935,
      20047320960518937684459243280682564147473273790003071486783294198),
     (351978, 196,
      27991209219961987189282490429533422590072764134890093124401857015,
      6094358111396742471277579230991856078620623992960680941489350470)),
    ((237402, 198,
      58069438632098176560158175320068655228576820425176474082791628862,
      32717557615384566744759848252227989654174051319490712118955230289),
     (351021, 198,
      57893154480196285507541447869452027916106405643504798579124497592,
      313224345079834258495908674554463950057455619004766031462599012862)),
    ((235293, 200,
      291929827745938429506489020968097692369488014770816795749062736484,
      641932553405049713631193580111824679000927336073166303754480117872),
     (349785, 200,
      372126268858026379612312194711467540207366123960616348201724488070,
      1049969696466549510341949094261451476523101390596947843135128704391)),
    ((243516, 202,
      2970833566922022970506967719395799173408547700565983752633523586632,
      5788451945138421406137784733387191680551471279658216419073081317574),
     (21876, 206,
      4116551709587173991305593959847150715064023474185557216184616149147,
      8237393820551588499407289068780652965575559981800256410383098807390)),
    ((245403, 204,
      4174623215900654235486822058099359360436458303658093915781763894396,
      23280852817082597478806385841850451627416888151390576932843036161485),
     (352905, 204,
      4879874526046014139746379378919539950007674165955938039085123920558,
      10285951528491820965476388475666169006685034350927490307097095019238)),
    ((1040850, 204,
      14666956853812370769124352496437972976201198968367987126688856493678,
      23256390405117260800393657505179793048029374751914965179079583526911),
     (387165, 206,
      2579103963244135549972423162988324569613858057741142427186694169709,
      39710278738225910872638331844779073060915166945391340042563697589332))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 105 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_113_120 (i : ℕ) (hi : 113 ≤ i) (hi' : i ≤ 120)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((259644, 208,
      69323693169624659899123013828999988064087160308485595437216077803710,
      355498283484915225176950887313510672985989148515763749743993218102176),
     (23130, 212,
      27588975199723816557034051354191801929080650094883954051044777774902,
      305150978121914401077553248174577812100934541208965879008705415253223)),
    ((242685, 210,
      161383757410452237655326790716099179434062095407373482381452010164023,
      1326138539459816716092132581286738391255333826008435098071222927118454),
     (353157, 210,
      242504204080179729954995793718346772036507943164120341787542461753957,
      2278539951524826718121533653496529262275903764300723556416681048985805)),
    ((242613, 212,
      699224623286080244958475721129547988794882177618441226850247427351001,
      154555450963441328006126124142792585522992688424887585169798670171947),
     (351780, 212,
      869538800488291756491152440103675535549571773886792221177675956284546,
      5054039018485014036767552111205092084690518661202763506152691537398594)),
    ((1045770, 212,
      10550934282528464411167410695207400980636417678250811408242546852511039,
      24908466889468575535331884769223908948433836064996343504101869644727365),
     (23952, 218,
      14980676113050054471731218966510373278911237546535786658574490821069899,
      13757273848373031147305713602628828283428678169742615213489378975014966)),
    ((980841, 214,
      227705716929482687097134880775271901646806987953509497021535790913195,
      20016270488410981460548002145554423821405461640100572694747639241698774),
     (363273, 216,
      14611060876219790761703915667934059514969760463250445755596140088292471,
      43362549880688198791687396335585472305642107909635910501643828045715244)),
    ((1015599, 216,
      191737646328192318017811092920996590302557215314319281467063484328145260,
      284665986165564912770494593439796063734277917062160790238302791513260929),
     (378312, 218,
      125775272000093610078363680831146240940019115939650120736747305527890717,
      37579585765182482398907137443398603057361153549705215329981046402229809)),
    ((259155, 220,
      25219308641680260702252465578923284109573451971151633321822223689199924,
      21926629523959128551771268531200946966645952698850775903338618005815627),
     (371058, 220,
      342031027987846791619349176240337341455872769109594956983078253941835434,
      1189942060216944085432404403163357282707110501826525311946625531453405064)),
    ((16317, 226,
      2454466365004280872102382542986718374152637219841009931073448185830421897,
      1117130609386074118381077547200380725557280949823466745734728141141048702),
     (360345, 222,
      4130486291686711044358128432842175233898160143035779211269110411751174836,
      2916645265817645882821655358465926822218924775079785988906287322429363162))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 113 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_121_128 (i : ℕ) (hi : 121 ≤ i) (hi' : i ≤ 128)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((245058, 224,
      570490944514478328324776053719489348096563252039918139219945380354180667,
      25974755692849237510954322194393011773288959478990042444862671990974245119),
     (355353, 224,
      13487580958999384107161250392890411521039065466954533600990190780333258423,
      20225831177235775514842492620246868308226863795513416059222391754594241273)),
    ((16305, 230,
      11932109844775975307235241583004425094642550049624997760761281802783317896,
      10613128183292064275862764971199497062036738525313848727678743637352625584),
     (357717, 226,
      27599555572079487991302205802873048352411529490328693100840935623025821571,
      98827046277545759797737776265045572318377127822387284421769133357978722027)),
    ((255633, 228,
      131373861687952192616550490622035603733616691933169866579615282607399096954,
      77781046216871227652138586535563831605778080387408960727898510541833150278),
     (22953, 232,
      106972616089285551311639245623516179852669844399299330279089985981557523704,
      363793928594947397021723698795489191050422203625095761069629118828199765784)),
    ((248427, 230,
      840085564012143738776330712077498096200179315052997833741248438025948496604,
      1404698683403932387492815203583044248849423841982967086474497809315689938326),
     (371667, 230,
      779823533584521932496819839585618127784350045913526099349162355617037895223,
      1283774287743520682008864415301798083079968292688088778965316090868095999465)),
    ((245448, 232,
      2135697931689300337602463837000823627700211136344802734586243600217329974923,
      317786579929596347181952893238689331005593673459865374021917477056642508628),
     (366270, 232,
      624238677877517487694360455638539462803217807380554714273625016637325600508,
      8077262074074216716468064166955723205166502101279336312396629752645239783489)),
    ((256860, 234,
      4955046408723269216011387022608383154844216799667416725178804882346922918626,
      23623840726745575993561831997500568314112168326723965995350743333374499933383),
     (362427, 234,
      5761380416741641265054144422289961666195678228437306986461839643243039379617,
      9894879205630849096956313608063145698775596457415153350169554474630285973776)),
    ((236328, 236,
      21585870022315433867787996105738734318029232410465637820894241907425230749495,
      89344610705507169459795300205327351362083221763854045499144757367235904950505),
     (350070, 236,
      53312470108657255811776532929045481014510983727422449715031994679140789448887,
      149920725801524427476279752115723071990689520490380272500685006134348057507553)),
    ((246591, 238,
      175664562851076614746113112131435196597854684720612253415726127732957834791020,
      137165309054655189274852162007000801302262777137278520612115553763587337673479),
     (365361, 238,
      124549275702830652025716296496518347202532377429510754521770508117489839265776,
      263236519509931848154984171164572430873631935282383073105506690342888707136415))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 121 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_129_136 (i : ℕ) (hi : 129 ≤ i) (hi' : i ≤ 136)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1000122, 238,
      877895244910387378690430122489680824109338428521545988812892189702996898135212,
      1659279899398789768567420519431268814076095485440904221648751376808284707957066),
     (371238, 240,
      608549560206945681496583306730606733399307549940079269321218870224204573613701,
      740742215496499999240881878924026752451585641258637574606477478416148684535452)),
    ((237711, 242,
      688794563242803296118187444483359736234653279810748979297665202266038834378378,
      5925737653015155753105956150629122457078775562116844051721974584265061228775609),
     (21942, 246,
      1946108145581979205241389125298935462397054784406222236061714524023056281986927,
      5785728189502447989485239583152042485727075376274654585355268596890991850397554)),
    ((16020, 248,
      4304114035143688782955692096543429275831182860391065597715673267226249503803665,
      16109201151060380904937823887337593783355160099132160133414165205457422533367527),
     (361203, 244,
      17424259371088739735287317094852733257367618192677467893439784498101141738990340,
      32079345869357434769737893948280922659732805884634381609213339348686860013704293)),
    ((945603, 244,
      49647105440415356929560270264779439656000270330059772817084299206056472356317598,
      32798201387362665377338448297990931784163035315131772689926115847021111763447148),
     (354300, 246,
      48920256396175546054477383496743602473704687072968539078818317959578955342829537,
      14642118565228962137695850810565364035472827776505338324497233563245675666060824)),
    ((241215, 248,
      23894338952314675779780444085102615631081348204609378681571795000912831739601859,
      34564585783390379825188399061433905899046493948289173509517728607892021041752693),
     (355509, 248,
      254642388635046417692671515118908187806966553527603679058570739395721636743152136,
      75696952472006025812592173234350206718361172304204411033037421698850213536572529)),
    ((255180, 250,
      1444434282275686568083626795475495908028055977840725181538118603330891136292964,
      658173479332800272733543053095581790827002308517993647330562930803746546908967454),
     (357435, 250,
      1172951041079672596570003369650007697808746830539065152617171857353620897140462507,
      688660930829892726980840655259138263286643609584270977232818976627091287895168028)),
    ((1026042, 250,
      684165479276068987376097784711562577962125629750484122680846101031544587765935763,
      2948467446436974801694391581618312905206253761413887397046284424995195966586706490),
     (370938, 252,
      2676254745765806941484001052344556529326641235706947129780173351947803765454804059,
      4526566135492011706450930108117259816404142979919877123647545691386735040590824961)),
    ((15807, 258,
      827389901830131136328056123415483248051375230807709565592550408331267602887278517,
      9168814784399111280571202308122447709669572420633651386570092854142452634264063345),
     (352797, 254,
      1333284612804733297124723883535986587534868180353030111972492130488225755079586856,
      3855579036338343934099367671319540796742043370362666360246612664375799433963225990))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 129 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_137_144 (i : ℕ) (hi : 137 ≤ i) (hi' : i ≤ 144)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((257355, 256,
      13341628243550534679991141901010882800485570122378848924473028316614023943613579643,
      56907478114263016655781640277058556185127628039726922232529503358501629716973984966),
     (350175, 256,
      64722485833394258226201240024358712751155489970962092589388205093574089953740625419,
      80434557327714700720273024419203875687622877600557573084443754105297634324087746308)),
    ((238602, 258,
      220288408500891739997013357084523059720333565251998239681775685797218403173613616089,
      393099479653921683602214392990956832786737753045669696212284901725829551213645839251),
     (357210, 258,
      35461211282928782747035200300300289333216987380033483179002434248667690638435309046,
      177191815405535650103726653344890171442615527531802083836059371208227536523388502724)),
    ((246663, 260,
      457158954223338552788954092239117623421362677894920516164608122085604030031989130344,
      1411100214647224269762296531507863802660350706990973800653837700978542930242699164817),
     (368859, 260,
      1059920861526379428566317553381914584874989306505498395398215758818389342130644555409,
      1521484800222129465728238581089716784472335578363566543043881875281500307647298914160)),
    ((244605, 262,
      1651219931508408215628601653939444071815781428610584010674024805042079506990253077094,
      2346737657582814370670706583092706949281925220291633724118207206787906533665306327627),
     (358572, 262,
      3254217524065031055428147735432561336788382574032771454240447389200362248102947917903,
      6453109253044364583613670749647186416963926155059676528129712037019226524799314014363)),
    ((1035066, 262,
      5857414080088817779033877776185998328217395154124953437920676657586106620070004559133,
      3689984564479852723150994061488471166148579453099974892685742295701563840859333668510),
     (387885, 264,
      3200851060964898985365051413824009069838943371976313916361283507600545716818117978250,
      19706400643425284674882277040145716137704048961486562775788827903911857817381236758196)),
    ((249027, 266,
      2643922409419667782597709910268677412549379741818844695121004885144092253372406966204,
      3287741843303737784491301134052763356893875672160354064208944749797457347431268976256),
     (363297, 266,
      53337911664329653321785763397823944166760724088701947709891260199394516019889619625283,
      108569746589341069039538450374173043822463973344041297990143615580097699042591410040272)),
    ((253404, 268,
      185068531888870901880114989707656980484796265317609882454573723630526223333939865997070,
      177613569683815989892633531775561016327061038750478381204230094672283715324905899832358),
     (369105, 268,
      243142512523708760633601747171517664295824777561913928357893333627587900873834199013708,
      414897349504421376274814664340211133782846253925801111292811871406105969835961921499651)),
    ((233610, 270,
      334866194785947427475171645341927836110191934219214427547303405608554234978789893411573,
      421258190437444730933683207991469717803086012676848261304974425841441500436283016080345),
     (350142, 270,
      448373095560653605594813615883910366122296871630075765744581507126559094432135958496706,
      469798781649378391597801928677993324232834029318300411744736121219173156817189996780550))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 137 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_145_152 (i : ℕ) (hi : 145 ≤ i) (hi' : i ≤ 152)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((249894, 272,
      2458496236343675761476687386684885386106875088109817180136568728156316566202723216948301,
      6788700666341213057547481965190667103227480968882477101302682188597742842137015167010864),
     (359853, 272,
      2928642855828000628598390606671900332530517921555344580407870931902893900679247360557972,
      241961024457914709767141661446591522244944757243568050910112372831810141537173953164191)),
    ((1008015, 272,
      1903220469972937519895618082061568164041844129038748277255121875074741492277411693306652,
      4664148183665542404621861670758705064881661934780898394062314944060428919197654451357938),
     (368916, 274,
      6829958072423587911521024539527511255735102331850758660943180628887316454833625079217972,
      32829747684259460138928867933577725711624771232487748125434201406110809026413548509697846)),
    ((252525, 276,
      50044248810522928648106702032968930978234455004288314682283310805066881964576677522359611,
      10056291697610677860235119343405622765113642582798035471999482825901634041415770202052898),
     (349530, 276,
      73967861892040105009734675798944109589882517782751470421261399512927491194594137468078561,
      117365954395001714165481127927175797767524856556747069669746223157502738341123032600269526)),
    ((250191, 278,
      72756668118973810589745561013069298905583855440813375245158927523345698421427139771742220,
      165564275597628413495615653807936986496397162137334328969439394433902636688061578688071000),
     (366132, 278,
      53370431059341103997495291969755147989020625158141690970746174969445569006040264459679608,
      7212079011214320143882819635625428953230823052692159241084333602747563226454657201957550)),
    ((234084, 280,
      801765969773529298535433811635471761480532090275304011508844226333652426866786244929684672,
      1235428931175042816423462281205391427877258413469187262150243008001041947506781379669804101),
     (350829, 280,
      598883790088839871984981172641566363511420603087173123342276002375440467903663661970110570,
      1544562746872714981056764425731146355777707354348272761302122061293075933603032857898436673)),
    ((15816, 286,
      3740021282063732642391812835829187781944335653699824769408577451898664287512512994765611756,
      2542589461715126542600762824589075996177846601685433525432782534983186625693954799561572017),
     (350436, 282,
      4459917334971438436974937957039316176902148014087446579299256969770838216447274825819643697,
      8231337083796134983460845856378106895227264467610917464907764849428445560741364088520753350)),
    ((261294, 284,
      9426164791388494881567167530708548519373996891973704684499966472770230978188005432555623118,
      4850792777539583799960779301108915347035823904055461080724291278460832782555041054589140519),
     (367530, 284,
      9415453431165726305989859089850516832727304069903911344113869041197331512507116943920995830,
      6709056901232333117408978994880069570919160738384560190661432893711046439382972306834543053)),
    ((4152555, 282,
      58550984771460623830416389909648990770690673548194987852601149898384415798724811193058787442,
      51094013421468166838887628315739882884197335505676427915546676823551338869280182974101261164),
     (387612, 286,
      87148477396099912339397431770318050577895158008240375712324584646281261838303040957276145573,
      27727398655027326882060955224874607792392222338017506910952528761924806180730590970065500615))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 145 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_153_160 (i : ℕ) (hi : 153 ≤ i) (hi' : i ≤ 160)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((243894, 288,
      148781118882502393976441468542209823461813442559517278126482049987816912687472270498437279295,
      126168035640228172480805576034763135299356733074188619492002785496484276142734069052122336191),
     (359298, 288,
      86048518650489151337980809961231600402136256095363015776806864175306342930599080909602805518,
      229102496776439054758251011022823391751733530520787837406239770978938800512908944646632100627)),
    ((4065525, 286,
      956715815620004102014357523040370858352643932297390428757181471100604378733079805144562193573,
      1184839950248180049564804330259800415316342730892771786579177765901271434491034500426145177796),
     (378522, 290,
      898708665646948880115115149161776412352789805919863762543283574944078907915290499482082901213,
      2136093727929682968416485704435048058428677892020802289775779076368304240356465163507558498204)),
    ((242853, 292,
      2702505115463972842033130891523484532980232479095732162598018915916962932201243711720954056477,
      2325512472919073643973058460765209330985231887422243101184930347599905787306597070783911682431),
     (350925, 292,
      3274730679532149006812642354292865251541844454407062237034332430394304412611732129374755841397,
      3478630182630232098255459101854925525051605764443601850084511192410996219622528844910656114538)),
    ((980925, 292,
      4709546942774117345564189525939287977129917227267692722122663798734343257324768887097963063486,
      22780339341990206096489690056899210938101071549198824102053969104475495180121152114001303157546),
     (367602, 294,
      2027690868485577213698423240363944665648596975051740763854136429082021182934931441235327352355,
      46578244973320232869128794673898028331897707351594547529158304173266837691924917797302692618177)),
    ((260964, 296,
      52381012790263711438019873309243003923419345350289544791963369006853807552965159136723119555426,
      99801826042597419381059098242768871041613064341269389190905162795871560062435509062626047360256),
     (359874, 296,
      14134392740084284280283177275599953921086539211840963359102583346162371655537002310493218024791,
      31371930700942898850344511500328305740720366160969587122451928162013285170583300663942901592662)),
    ((257811, 298,
      5769939847126998561051642514990226057883380226562444837496476602036728579059372536644085296148,
      499963078684128581074903192957602126783993165044058065495165870382604394486813578053071341822589),
     (368826, 298,
      255726450833050719511525013908505326099153664121655978425151391058649551565663932763415955306131,
      588696268278693689543392605371289044029829763334441563223569958839921795878656031634358669609468)),
    ((1032390, 298,
      653651071413047845719078223625869701297415810424246671041751521548239374373126531718586590845249,
      1939125917480710127167753176892514980330579774769249105850451047189918241723080828192403028828720),
     (383859, 300,
      1099503559368730009986075404853818590045423522124034633651590436874988537228880923628152771746382,
      181796358599689205294136925673418533760808553559860384092031154364964617377240379163062898306334)),
    ((250482, 302,
      2461928592204683746050747252693036337523447405252233724252382109463741182498554265137463232370047,
      4436018992270262503797551169301194485256173407775586030946006593724771410791830559765385600007093),
     (359391, 302,
      1867106616827542881264744741704566884788802315388184358870585814842210769735529071908670208579529,
      7824822451970857022115655978070050272813160917432013982752230504483334099059330087045102321487392))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 153 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_161_168 (i : ℕ) (hi : 161 ≤ i) (hi' : i ≤ 168)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((260460, 304,
      3555566410172066069381249431980564660673511475390446183174421637730335774434519591486160320731049,
      8494360122203407664178941362310682071250945728397792708810356514750979097566470956053347950956335),
     (367635, 304,
      11887283249884225749747194925637401109856760895843470399081314099792203295664673306276026282220874,
      13221072804363296338918788961438900383463991224385834622659770992594826661525480012004733744177338)),
    ((243810, 306,
      3912561978542469264136467042911793149609756223584564575474381789349455751953547217697622368726745,
      46655731401626516216166585739921557138643512454501473542966899788889580226349652749507033522490895),
     (1421154, 304,
      65387009906730721027100083659631024587222847053642525920227794389334349344615155622690086251690417,
      142278663420315115946629815305602448673339358307145476952737781294261549585531712633987100635077680)),
    ((248703, 308,
      161997929840184180329087300949575151873833441436151041816536544097960144202667886865184473803460436,
      263545202490782403768815764498065835350707603072974440697749075184057400519935261875615170784468730),
     (23295, 312,
      302078142366920111860095343493201498806992700538483123073781963150255933447044358117642824030916136,
      644625683396496616940378344995115249838337512258795563730492574924001458539570276766785297630374983)),
    ((258612, 310,
      686480932586957234598719647266446230702589392203560088120234599605835042269805501566571917707056886,
      1076492363790009009501303526811527490757423506571575753958917861192702620497105467395112456428820270),
     (376470, 310,
      1494907985740724317142265752534381811922676999149770483843151566548559049397023798956863577213068709,
      2436760283192655149397645697038634839902920554013393876603095252197381405906862667323159162655368559)),
    ((4185945, 308,
      3412799505086697763643926148528991749758519083607970654816931633703748982120755269370716372219234262,
      558618172772041647218840179092165153285830526029538120950891841515363154808600263067599568066709439),
     (391050, 312,
      2917024527355959040032218521739851397093477659585989852063071089885373269992888441923782224772961951,
      1971703547532616627167042321805734257077814422727797289039076441177917846719116491332244449546485134)),
    ((957033, 312,
      2085097824307723023252672593412655608315641003629255527602881347503870032456255421345386554869670323,
      27539198168233510280294447840419001345730545952055334634123770215232116145061989333145271347066856701),
     (354831, 314,
      9038949595670454234548294741434675615627198459304454201267230697520609243037911642467475992812419891,
      36634755076933710070540785045299670097198663841841093417471701555777924335277631542711908480543030557)),
    ((241053, 316,
      57599317611052237906992033302751464799134469293394099296417372560943236679885382224692855942627616641,
      63055542862010460163533621385123391213962068601123142747954640723608146066915926986847363005793366281),
     (1427871, 314,
      25744083693307629389415388499356525758767965230646309408928516399764096438228984909746267294548041379,
      29589824020560233993937959534344071335263744050859295092596206554007371397709055655238327923550136062)),
    ((4176081, 314,
      61835213819692067878839726123021761160190285474885412378758723142114141860592238195580862385302926504,
      494716881147902302242049842334380187981455270240068571609788462893925016967547841456406318693822876324),
     (24216, 322,
      83794341570357902551429248184114405265705839958619823112213111583906936953935862463420884734528966452,
      353187563207906064327989232120839115258404103141266964099324989936702585019761679707743268451838847877))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 161 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_169_176 (i : ℕ) (hi : 169 ≤ i) (hi' : i ≤ 176)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((243315, 320,
      231780269149323462098455775925593162308643287208183636006874312541124745323089138699031831197417929169,
      1245896642093691780300403325268364727114541029504756572122394300623787373761699083496953190056879179453),
     (349785, 320,
      596099835646133281961085860411060164514321509749319335187262409102441867975020025953946327899081473473,
      2732831002918209149263915865000133418325829919134518144862303268736845670063111109472539988937042603713)),
    ((236490, 322,
      2801415603742151691857902873720006264897161065371228910862214785476244752043327155176239935491546884687,
      6206041071309495606241689700951626162098923709624322671926557601457951203995270473465695563555149979670),
     (351075, 322,
      1044777396261359267518609866698725694262245806003184461102298619135530512165289919097665224350019383547,
      9916162958167624977466857277999924146572805195108690412091090798452175074405685389619070980695643178354)),
    ((250023, 324,
      1762180975658437934191911640287710655213128310372119616077293227655230566282158649704873013818966299029,
      16540483227670676574591983018928213302753964402609393367201901852728975389791737021133660819333774155053),
     (361995, 324,
      12536224991945983011688978383577272297175266594544598811368284656874949947576374847356503245157017285614,
      20410606511116415807929062385222154776242548560037868618457726739403808953219874242655319674550945370707)),
    ((1034058, 324,
      8448261905354117245783012024730992968303192665588604433603608364528036461357782981874610698790305001629,
      61365828172725161960874667832856774305905084618602903877924634225173448008749655760177080613808508720428),
     (371061, 326,
      64970062649698857429207015375069481420928074482713190738399685068469530252848862981471847320641506049095,
      50664495802856336642560898175559824165647849477267567807615277726603173022679948140235313551046257254195)),
    ((963771, 326,
      10536155544788045277016128908896831558722040848677023301874240274848379916391604712748530119339327021375,
      280954654131220701243756994382479064519844765753920513495224764731899493694895027723344733831512953172467),
     (22230, 332,
      127906726252511220150869216722183862815900086253940077265878984592577725513926971167125110957118348892884,
      658693274402415646787904105048697393504309934122631633305694342588072879748575011351396929523911387303853)),
    ((994809, 328,
      840784834321788245454073187821947470154307333095650451703551853802787499942545590070272212290944113875100,
      464026306297574507122071547233614082705127917525424312678775191152100787551115367224176174479824308520255),
     (367431, 330,
      178643418117119514517387335619859831543305281183071426616594114155598422067187953663884083308327727064750,
      1438729148434842886442686714916041485923518385326404553968688187952459240739605248975450070814417614881605)),
    ((261249, 332,
      4542436971567610535702062431536172069526410984079293019657866292925931054583524728045667651015873124867870,
      8660639393218535742911840191726207410122029950131171886382848460039652310632749471144312566062210945142434),
     (353673, 332,
      3654071049373150794686021367713654039045930452405142517719184654367834959295064298492333351076254320313216,
      10225011742460672176249006856549048087301484362102692017690287288143400032967502627588834894537580858882514)),
    ((242082, 334,
      8354470201012160971258954661591299474836014502262188396146100906250698344983242885949981259085886535768786,
      29418812876509772695779341316805720191407719487387721424263321051478670358055031077758443238325372528786218),
     (1412163, 332,
      23927576246367261188818889637372940210440881868302702899171608261131213343788392747062578195060792709125449,
      47698726243546625518706715294227506808889018291177397600300075621582880247631024647483359692123662071418456))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 169 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_177_184 (i : ℕ) (hi : 177 ≤ i) (hi' : i ≤ 184)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((937317, 334,
      54396154324120278101123370591215056933149971006774609876034566461755861718629394938552696212706313406642982,
      10164798149843018774759393637312563947810297977975093781203733503509553151561663358011051643824747573143955),
     (351219, 336,
      25217659592243548826104357133772003861951819349207677878341583175681270003292475120108631361672490771783004,
      106546588907685795679663729953686632649506402024635885751233155028615079654457675493067096326458796207258894)),
    ((994179, 336,
      237020881233383816419393303224320017401418517333298405631891452322365640375088872880168816544759870241202297,
      264506173260940099302469321362809084889126696599952408819569916843391764713737511973487992157358391792207737),
     (372762, 338,
      378430000869005851010114776313348648591610694427283482755900676821336526257851984742940406641373027339475727,
      722174488000186651877103678489324574706210634888650808034825964674718608985039762640535879496642558779235266)),
    ((1003311, 338,
      890913813402567420542197529606640834904716586390408200329202482145457172827286820607020774883183840376221995,
      1969024782320715852474022158370047735972316064364965499877672509602010354512486489930829047012132835688621355),
     (367578, 340,
      1092219901387579791318236184799691423272011621761686464456544396354905476229167991912565763040250186825447535,
      1084850351651471072191429634676391985583475643547551737627631330864640591175441446399509507351547353777815387)),
    ((1042443, 340,
      756989980795796270017869327785771391388412747256815107630694369179955807613161788958311087644374513997724751,
      2795843812369246544158727478527569190592424105227809217596512530633299101466110203757819195290235784562848773),
     (385641, 342,
      2045510354879107258901290949242647841647784567443884770813836472746047258403832926557642992923769299846384195,
      11933038101195819283947132717794387437528469942326094798501151487535017163320842679624817388636862126904790349)),
    ((967161, 342,
      1025722942385055169745538375267270163199590878640778389251035738655572708531671850470859110540767028246425884,
      24954661427091638932994505682120799668102133375887697984447066959187506080101176105799294314699265590170768162),
     (358983, 344,
      12890228560892546090674201926584138533178710249115677616120873594280188995664021988733252257712851362084809541,
      1510962939246671989615830760317032432254988264571000483375064139126637700232702680771925194582348052432590208)),
    ((1046859, 344,
      35079263324497467398333958985700298840133995636512819656913446408112604503942504301686740636124806831491663593,
      132256603888515460118875507390612570764837059045518695105725857324295806279306120494346337969508708522425840646),
     (361596, 346,
      100501383184399953344497979129485091293430284646962700755622404826010025730660047892775493175612557217308491012,
      41479890662623474551887514257558679266651757111854682788984806291282405471063021629715493938295460321133232200)),
    ((253239, 348,
      228909646269865937367550566360277646780538105182730527771298166668174442382628810248157522349625090199424177731,
      70946372321288153715814794625512087123926811053218605704862092379172577899879849827376010018456947059806964682),
     (22743, 352,
      28448414376471601571630850959204264095493928774863280837596694202294204501849617357732009045475256093185074428,
      474087228621016229826601531879715738698172022618452814314249749373702764382159443653850609340559954855853680750)),
    ((982449, 348,
      1113334993111362732692286618012595998050108397863252672967511490919522672800748498876736366844970499152661617274,
      568945248298323391884145307682985150356432166434663833944826089659375982434300304885361833776671355095840412564),
     (367662, 350,
      456698065824510754427071411639180774807608590505706620966143984919878982159231309852451522188378971400302966524,
      2990941796972538512695038206413696757751535184606491804329878725758745990334032259778975099773203884016903681071))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 177 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_185_192 (i : ℕ) (hi : 185 ≤ i) (hi' : i ≤ 192)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((255528, 352,
      4517263168274681709294620877208660644728821971856021447260897671787259212959192519257753672461374694901695144622,
      3087672141417350094952397714543950273281826907637674323584064083652334523332499511341722110697541903253512977452),
     (354753, 352,
      1479952363016739807659960694230288083688061611153635239739101400029095353576405905095559758854712778940986715890,
      6098974410652000045721886307991225521079023629223188667453456068865543992771549630121989882565670226024254070342)),
    ((943719, 352,
      16916708576494295566327341482123122839637311568573748856313575547834453843463944149453072044934508686185493055499,
      25144929924728198314254951038509015585547403355782060005766163968839706127061098701087724729931538229143187660299),
     (350991, 354,
      14315268247367465473866833872337178431882681050374736809035768852951953442462107884217964252996312908815192962799,
      47906673128881700558488318012255320424071417188043621784364110023463849129632064010561699004704104920166484569697)),
    ((240945, 356,
      65577557618361999563998990149132735242601038576215875992391505633664204296833463688625933693140097258176945814921,
      53029212262648905774905687104018126559023824365618564106071899485174587032003274382409668875805301387584720144718),
     (352818, 356,
      93546344815843379882542239620555489344861872795510806662724430193622517562661730842036822507206909831246142202304,
      12411302182350877472584797868530607643822198411434231581993446656541418787024001344826904536008191973163646960341)),
    ((258792, 358,
      144960542696831372244141102588067410590475588011634873632203798217308082060289468384899045220931782784740233126642,
      448216388067885619316905890573385154491261310432660915761260231350451732022054008145676589979735522473494702467197),
     (23910, 362,
      41332082241608991255743042647301964892064326262884265267465870187798926840132498851283746197829250497073926737926,
      473387995243166974878102176412743982659551330534995517160559844344202422190118809298289776040402653107017256020235)),
    ((253908, 360,
      752059307140493146609847926142307055727194696628320511605590231377101768481808006770784816061785189589270392364824,
      661191943241759082312606023598104883715626539460102647399334817815821344619744440620812177547356111756154572399996),
     (351303, 360,
      1552427814798863363676157455325170730526939468607111416612746845984310807095914971509578475400884666232374191360314,
      1454596676001803069481258588333974067655061160019896801201874723842043912140717852731189425867543353639232977526291)),
    ((1022538, 360,
      3907959660143294880119215167269528819689623756722030156908650397225956488526254425502177246636236052822321107639690,
      1807027467838281961433283606802343382875369051864911267914498467062186081433608831747969261143405328705942859914258),
     (379395, 362,
      6218367904306716693938789352028050611082515064359218425624315729983067873441057118352953855111201450279169107760755,
      13417301627685554080776214246858735052771264115265904737481159796856418027992713639133038380668701462188178540255723)),
    ((4064613, 360,
      693420323566820225696841961042403009040844921538575092134379976215784539625831014846806065736361318230865834100675,
      7271368454908699811746009483764810785398406161708760826325906174317941874964562630728564594505074270639030095586089),
     (380604, 364,
      10328480470192480819793430545663881125021431243942200269044923921570720804148237416419431489032543589903494805618319,
      11544606926345949431504398238400738251600868105435614814195895470721310564095274445228951508373708810377759558790050)),
    ((16637958, 360,
      35090626534585477408722197066181711142850287524421979901483601005115246773832116218108441135638251711655154998748723,
      125251435452251216824077215221577045007256286555355339026602677827442635881976650390674807628881827889026546895309553),
     (24291, 370,
      72058831835910758792945133640578968835075896621548806714401118773595380990667132476565454139204195458883867086818936,
      194547443499156657338068755504179765912750127022379908034669535718727250487081263916257756087875625533261063033374624))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 185 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_193_200 (i : ℕ) (hi : 193 ≤ i) (hi' : i ≤ 200)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1028577, 366,
      10714634578340410909626522506542977645238385676493066311742486951743780087724561192798893801447342048990342994287320,
      138795969637750239820895266659004581650168343879647175211738069760527898951609735608130149093492058223414917916642307),
     (370374, 368,
      38330708799750984270650440106186265092894070455065482169531421895392756485941274862293295690156871810528497913974738,
      215227005730558365752015467499525919775968593022153233940341600868868623909892925772145845142501609898382044559088596)),
    ((987309, 368,
      622433860443292175154209978600905592067717364564904850299088530137976271186330836490579764563457548063232054210884113,
      903136730249518681082163430723030237064841796683791750096254459606534223074020102561972561207532520297201089839592933),
     (363420, 370,
      697513145457821931911009064944385347181681408764406592040441461571595405413888427154584115818233634673824450445410519,
      2222720575126221368746446252116857307984775872013741818402934134403291388562230870759054472519399530897788507147890357)),
    ((239880, 372,
      963480348453294135659793438145676751384093267766133761192141557177871185874291455047335281356018202318163915721349895,
      3448120307580198542353896855939593285429581729415280733128676241127318307775810816916912089156603877103881617584214394),
     (356850, 372,
      2899949479336009276986346501210330731933953838165938499775264795960988652794118672824892100883388656111628620795270474,
      12179496125581793040549385350711128898398164831306052834081986604483103945521443164454991212686639614353699775400706892)),
    ((246636, 374,
      13451691250889542066723773342723284768941836105813145768212894587760528277771732053506886553249472151472464918632285210,
      13473583060419035060953248265073196570152737482068010295071299416957623744914063877082885346103348682478325018658247646),
     (352755, 374,
      5129546247922380672990524750184567958682587964507471630506950286171547191962704725245256808121793040541303060614905608,
      8864137459516743598573194683580685438531524985074202439103450515142677318848528784814571597226555025745257347533113766)),
    ((1031646, 374,
      5490363801984074289198071932383072765939697244813542946427465015929968397037725652853653753379103088580737225890530865,
      137199636827522426367468889343748534485552066447602567680496807431568801292124750413026597395844056968279490167291008695),
     (373389, 376,
      65286046505354175462761976679375320507156459230489445155685214751814009931433385072350176587340149208285030235222574396,
      147740836464906389675251930332662051742708477082639355549588926545605093095839120783462546196696274807021600586824647452)),
    ((254955, 378,
      6320146472656244922360997776316631479017385624447553558900337353991926878188860727645318054538616340032726281638774725,
      568183436106408986252891421564894464492022584089534564175955098446713264471855104084408736948822155392145463060441576358),
     (361815, 378,
      237114272253428150012517705697038899530442737636933455449729678480556208782135878843951339279230993396861112807900836453,
      311694961794437231346086219451257634359971441771370253642474937428728804260645594474760928034259657062487458730848450663)),
    ((261564, 380,
      375565947371765935354906242598368003430827938747114079629088596082324091674624403491119214818169557958213946065298743260,
      683213572251131039741664278134595827764592023485692991922638170575729818564454258998046741957838478946686022579837980581),
     (24270, 384,
      1605254071728528606312588733036880982470175366294534762658642120041825877740856982518730067566497667123431949746512067737,
      503682421768317559705388222603672856979920020320275499768928984023677751853882633519693430932161737097704494909952672840)),
    ((986934, 380,
      302296169792640676945182777166383779616539143270639900738488046820295220444910871520802310383546297583292098990476273821,
      2299807808749646258112008879075829287134138502835275239190880701911346089346496173958936247035447736097270346242673290463),
     (1476375, 380,
      2159996098496577248480977562794934228235864002684981305408586342645305139483975534563797581289505027977510743664813177916,
      11873958703452320162356865823540581362654113182824064751951127961897734542202804375381328928310156645238105771781437549956))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 193 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_201_208 (i : ℕ) (hi : 201 ≤ i) (hi' : i ≤ 208)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((985026, 382,
      4449801242059040114997715533778945228803258286481362520300521043891288468519214511377855705079551592439914438650957863664,
      20895847930301817107128576690761140453090722788373320563739776087959665603136038089520834192987067540879546494264950101681),
     (22233, 388,
      1105380599415836372572081836740010843641542454631377001841350077036581760355537837346113929633345222486565658718475135386,
      22802688503500341556943017042197133969570272844709090933423632428904069779216523833706301442264139246600358459801582124976)),
    ((247737, 386,
      3335951467157699289636735579989063224526687247284942385881205741470179777819175159853085814449349575885394733402054141326,
      110484410867000238218997384846642853873850238781057042655575798128016697476177524016737530979142353618790041461460442890029),
     (370650, 386,
      80845478701064749494779735683482068090729430489869956753993878703759885707505039288569364511817195808478034853283281072136,
      133941777358724138706847984747204754898390018115457667590629806007551684665699600535691896902953977885886739491075913588835)),
    ((261849, 388,
      98037005008028509614555294231769867861641978598424940472858037497613861009793879878467386776817837947902111447261922865573,
      27844588050401009041470211879427216513236426320786480333553885843444232667113420169997278994161524898109276730252164042053),
     (378708, 388,
      383546507159006241345533790544080542455787773427401353845775696736258582445153913927547898040823903851355108830248408364683,
      514724512980718974496425745551101234708606233711116910095434023705032688987789652008917146737861348122145314061173548761612)),
    ((4162866, 386,
      1260229375446228226820806129099068144016463472349526269490614899398266508204124655234296761926594949062746224387320449636543,
      199390294019277470448786863023081501675835989503413830547462762844175740030646647987491395769459039636830602159919842498966),
     (24255, 394,
      1050083431117479827351858741061461221847868112389741338642354227297001351225077574928965064693356298538787801731345812617463,
      2726490012274759759847802475330145363010116744046441886539744672633981968429766280189126423688000515673414215237220350676171)),
    ((249489, 392,
      577495052468875717643781436056469625026253661903871399682877580555726034430532365291318017712622805686193561313282796477316,
      8286216731815356111954781342834632869924927678597661476960646257234196830916557819707263977555493633857715871513035672132007),
     (370998, 392,
      3060612044582277141459888658942142509876331084310485825664690936341041906806532075719042777324912743136023934116432908454201,
      11621376031418592960934795289516404991137883650488021993911585571406986672229812803406378677314188749318094210274349388229909)),
    ((997698, 392,
      19347490224617227854755772980691711247248393803800637983595393208486566417622986678414937096146117700450654948830109905840206,
      37874912129167546416090488660608830886722882832247482048369765476835829617829966499545597365203721859936092120184509196834780),
     (23100, 398,
      14161353961324784377160626742356738663431359784122420956887645247081248068721895635667975213674759858399071536676918651620353,
      56784828098059401378903210673520612516534529719097657472916162870194031008785546821521106543818343905848805853054756212149706)),
    ((976626, 394,
      36667209811170909176588818288623099912101131825479831286984843820403728330021623637108886252861070943491911635448042969529850,
      139157801184090046105935690091680886766191028014507884854751508326699869882116297232635436790658194369891149311945537827452072),
     (365178, 396,
      58010115579118574140197514475946789161834778956286159667604026823081931951524303721279800185648152243334569315947442444067139,
      129345787707789987938107228012581841171979075866370141998863481290734396373270865803931096442888733638123699476698747467645889)),
    ((258186, 398,
      3577089034050064686669129519599490487598775000257017692838534579990939940511555228410384149748383955135207018317965718376757,
      53326049630536076805712352457848018911343734377667129129835272980853638407531044302674144460906618118441739034312994161740108),
     (374172, 398,
      365017896605692786887641166317644754111094731363400292123803112576189295272797445217130637553519978967273411121045786480905503,
      953681000893506821081507334330356280172690021789790688983315434785018516119279561874119261472306957910368973540304537287815837))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 201 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_209_216 (i : ℕ) (hi : 209 ≤ i) (hi' : i ≤ 216)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((988785, 398,
      840327456583441479019536723294691492445205941640152606382718096393480412968372491058591917049155087357135668161278846367563445,
      1600915358996098919430532369604412751053887837036740171823479083118438658345684529939280723610645551298022935128231761793985609),
     (370308, 400,
      739700935403821842350378442101207862686516756907771965945018975135795132890821917222513061112529336357790211380359340721618754,
      2095715784435523257051559555394254555855432788048205441792182390077099067551518073966767312345031747146478615899051635800658668)),
    ((245715, 402,
      1590835981524032679848230650490310324633394565936513950920475700836990996568871574012484401000297750595320531842369459914921974,
      9474886959682764662107099642364587870957392918844167360879121788772094982540345803826791371186234794356840921698916873833338098),
     (359400, 402,
      1888051356761713412003207722608363866179230088739282871852651068336506784325418770119764479849886416688187514053061004442825433,
      12864882204909540079270392474238120923678125229258779753994116345198620866463208460263242205791449288155690639618269080255110471)),
    ((249324, 404,
      8384670266955839785606762608894893108958888856910794454619155343710134854319918092805241652953941008147875591196040394056611683,
      39915655132640400176940624107046842238035249985025162594405045731905341620781219512924666160839768368221162752016481994281892904),
     (1401015, 402,
      25921827737812475962319795874798799950921305267998844062237060742273949727357656555533903569690201002788661876389418439513187518,
      5556780995557573692962162783362499923218054382830439547129236503479269452786258912914977357687757741208278308522858444949572314)),
    ((1013055, 404,
      32530500437374410243808007030159615719663082700599969275679538488826456388651551253401965874784834967101263347715975072282788030,
      119705038919234657784558846885296429083917530293240706089645488615947896328961169524445997236258512773502025859416847676030300855),
     (369267, 406,
      113266789402147861700764614626168206487077435054371630490274870083505067168188147804495940745151658920977168591714361386465122951,
      186888060810139513396799449236825122360189126028262958531155987876001224240303663815068464915198991113081549697809672371760991893)),
    ((245478, 408,
      134731181298948401699596322513816604733751179263609819670144385624166558947370557299400619807778815441450576061802334996442520802,
      418195405838822167187437681402127759961965279633112283027400263847952356390054124703291969084618633745685982737881738693713777573),
     (351714, 408,
      145031578671220972411902703703350719818081913768140567136376722130764515094061994448401143588717332568200491578739901694316646683,
      695244720922963371023260778690249472910121339827511572068602423045769180451083229010319055537081234772378310454974854444632417189)),
    ((984150, 408,
      902829670536717627300269699033710646213828052791439286465784367953882720520749995887815264563988279167868807590475475724437764763,
      650369427533276152155986496591247874988482996147334700122624341086122864100003516224509193050306889479427925379445980810742397253),
     (1465365, 408,
      268619561791212368730210535568183599814746339950754070655193028707320027055709016390065278242778244306619343194900164322177578971,
      631540892481572375102643002209759659497484731359045626765890236796615552596789240344106481851258118215224592083592596179028496612)),
    ((1007265, 410,
      3653490118464343659209425502331139086450614571540220305977263198153390191466288358571620546461836477703112063257842535599547449291,
      6787614487530661228957452978447512239375966345955173521238079246937065205292322236460693160373027112495828626461735363372986907099),
     (21999, 416,
      2256410922176203724310828253135495513040457346163770447471760923794069939227113019032292566348373637925597845044945396141511493175,
      8589513449569922333385022090366232011066183779984155593815244516348281690900940379113556735649876995985582861918280610195881278995)),
    ((244455, 414,
      14620242750088804108095349008713200738621658159902238875373416464094052253084673361639139440410073213528535329526395445559204523258,
      40783570518218360107549447248099707060781146823483823764323761717376601218024426785924083314861252648876206604778636442716542979584),
     (352311, 414,
      8717440790631774029116822898160905495299722406665730122343224787797215611566476764273168656505767615724900142325663030940595248409,
      25954520711480792384816439582200401256091520995716850309424675489207403326771794956437227477731107913767116843649069910389771655663))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 209 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_217_224 (i : ℕ) (hi : 217 ≤ i) (hi' : i ≤ 224)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((254199, 416,
      66680102321780976281719303018108690821077516741605484288259635423746553987955383855178919335831198812210935970660223391349142759501,
      111806342114065607033881705208574166566583459414656612244267278198647332097344323995895802058618412771682570183102673995250996857959),
     (350499, 416,
      105604464623209753254480812871959498463685040865646749167345694524340596733737094590495068873785276804393090043659096184341270471008,
      104290051084555758806936881672984569681440936838857113462543929229375568736053314946401398558343936341061396170707892130321450615145)),
    ((4022550, 414,
      199944664327617100584188517031014555526466327395476154119688517454301012627986073542746675989854357134850963815707797011276700549735,
      149780693071690364214820110222070546782012094172111809856363646704355080079384532156240733434552775633688792631000770117895864319689),
     (375111, 418,
      482416187226954135949664797039984945257843330274871780155957603087609252945900962083206759382547574086567875548644525896999817604724,
      223844850683711184581258190543492252828128248998242214547988764861351619935981335458351580469296624109689872169678967162674354738637)),
    ((4180734, 416,
      1269904902367453305166891930280748339506802928560012525666722821132339384465967936688571347788080961488668721463264396051870211279971,
      722862323861814898832486409554720081411505358342770079221919963997411485575617022909744342253258949517115585059701298056242620335130),
     (390534, 420,
      1308366798854496097853910590378745896225549995127634879941168138164207513024983367758353814448823569413334004404958097807940162232802,
      1842048612847814103029795286494723784512322853829258203044902724602612976718368985734430051349990504416205807884576831117318559539237)),
    ((249051, 422,
      566642659070962018412455363124802701584468271058194537623022354566027623955349602826452414367481583647626233578014340098025963581198,
      2559572256855861518125145022794216960934972640758725993474030787507791110957320567812376840792781660626636745513027007424328877755683),
     (366906, 422,
      6058077634618885110394840388439080461900455563921830846192928628294635071508718151492571807564799462633146792444361740191175961071150,
      6862026157817246833431523963942104098946899171793698901724604067917377161646286419087404610101958756934934762560977089015520030056996)),
    ((968346, 422,
      4493512409479963186207746118132029928507278041101700501417729243991794130285899161623433102086117370698140618568138597556752762931689,
      19074064206394012685753819360623959496155458975185217145042093275927951721317785988341599605511400807986906656804336879234867912261826),
     (1423266, 422,
      26185815391411269264711202793981862626086255717631159460271794252495365880513242512656791724074682355588161979642703319521832309564451,
      41763333005368528339380805557894923975040127956342272784792238289005935834862392764664464321833482609822129684465509079099546634538657)),
    ((993429, 424,
      7495840532569181836072432310285278685205273550992884202165528199423300071933831027722405002150782234818876949252692541637130046591234,
      110250000823389690379270789303106043785865717873032621252278162790919595402326625884101822784467160179681397885319267155669065653570225),
     (357435, 426,
      111980444107506338934123167967830759490014086953253873318321914907226873849167503910471387935048778531145103158754604463021135309551181,
      119994280599499689820373618657989085020149000042402929300916539146364460970127894671410983250260912491667433247924142316727315729632984)),
    ((1003587, 426,
      328707613845266598331878187558493831300899058846806496753281953887768084870624071549620786820880788994642715963401427097877572258728976,
      535718102235768527373775986142517437298615663573851330933856925446939797496091266445776705029075889148187073059580904193523581067004641),
     (357618, 428,
      256476448444724693259101921926165489318109130950330844441102104840925095327878326819941030485917141179405812462681313466835795140511035,
      143697552948192591652822702673921877972891579800247088056487676803821549017284856476294119808160526283794421725547172475523917818009995)),
    ((1009365, 428,
      1179502200354754474678330439938041982843599315595235231224881014923507817328045148681723047390320755923509419537297494162666828777660469,
      1908740419220962886746606329068569410747824502656295880734084245204598295179167238389312602947491372770683985248563598185661056410599843),
     (5725605, 426,
      700980631137175361922040221481242759954724286659037407032364135232505707156903513905217138217745435784760445199677158366511922146154763,
      1332382152005225283321413544926962640522631737955889899448357555816882477591710559674316433597897739989307463144270601367840165627216945))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 217 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_225_232 (i : ℕ) (hi : 225 ≤ i) (hi' : i ≤ 232)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((1022190, 430,
      5199302544923948027556532484793764783107889030839309990889067434126558065467374046889169647485934327764070999561530369965228990043762394,
      6728204946449766235679616454517170059748038666055219452948746419642834920828152832529115510030671027153738496253770479591267674803477231),
     (369900, 432,
      3206246992818244390282484423964589655765525332273394089509748042459817021758785586117801866028126782615239408347468212586838493182362838,
      11224744029809532982213754518377551714833554313631011905630482641162242159103265790653303247775269332969536516212170818668750450223856594)),
    ((260157, 434,
      20742447946910812935082800246802630380120264843198831653436701685051387250954605218028345450645487530720671054965726376952078721393074294,
      22951104147625955693156062119908010494215442099844100167780639870539043705659945208810933366496679960289616043406992830254100895560292937),
     (1431219, 432,
      23301166080143672086719523411961608197858114165850327019857628180540658907547927105027310443385677391347000553118977199425683390296090119,
      18792008245722278565299033376652513334597558723343507672796748621648617210687664082873469523139484021488786916029155233028687523075245075)),
    ((254913, 436,
      57376844856240853494033500704725013531152336635743634132804261166496815052525280000255147524090571917851453788718709496605142992902007860,
      144018836075560227618806155176399489509456589176880582228355212560832583408268278867684141402326166782229163183943914493316217417558112382),
     (376428, 436,
      81337453699544200409439722103955276041472169467285337693164132121326234325057994433152297310303470055832149116380347707061691750776566619,
      79417317339863131822253254320660554285279430065865065105982829941095761173805222510054388229367141590009487938495610709669195931611544186)),
    ((4111926, 434,
      52341080616510176716337243530823599531975304943650188770228237063855390202036939691318813182051379294012486798524369786019378697377555016,
      90973528419628121811529462650899641466146631869272509354818490611854194559392774379095289206917383406918867734462342417789068458251755448),
     (383457, 438,
      525181624594086826076944818077739050792614386123054453494984376778994488571018420327544279496202178358101973177553356967203035685264318391,
      878264284103689263490224731272909537318246515426447908344950806513736622189710689935524509742121266066067738636609269300198554678930912635)),
    ((958335, 438,
      696037126255701083894382105895826144876460230611767783275484451425331778894793116689001536449580765195406948627457554157323322162680607316,
      1275614198200895041909230339904262439858472268381969028187272830342004917203175189086116608940951475953255921557979448247002199789926413017),
     (351885, 440,
      1067749611158061745706596097415462939361464489018616067251995168421540881029659704131040438055098068592899231788391237965113843054972087631,
      3114753703822033676615580879131246867408691647994167287081998340294587317282735627155652338136170733777905265247704354338067263085447118010)),
    ((990249, 440,
      59261700495702842011453783980248292505841789625568775197254846352600309036686214197078764541562865802321481854534582947420190469686587182,
      1754411242787006923453037836696261953849304816181856409120062839703017326551886719953728245758650189467961402128058895204050123860312379471),
     (362622, 442,
      7146541646839448173066702688252952167544946682912950435519027957818695747188155316950962368347713116361626637597659649509786067004125388699,
      11930308579529494802009824681533036769489486010398821855704321327414085603556894758146596868180449623210485263637079395159210616009067043106)),
    ((256365, 444,
      2980185207396428365917953125315449880860040788983235611741408671467255310870945025916450038641673365536459035358916813957831631325325379558,
      1124713112063994789560517520319242126725411922699700418155822354674271920028515492587358336830771165460200959765127140224696924350473731513),
     (349899, 444,
      3417130044064379043271579605864084397967740461800647926481464947195257557254977774972014004718080344663993381200768380848027607097106824379,
      55164389238437219770785701077339657915609122013752330382989605363769573635490396537216436820305759679357580375885080796629445907688835430815)),
    ((1017753, 444,
      50484136889140524017473005424740112212126421996401361598338115897019667926511774837873976219065394499842862183807601225029337270119315917730,
      29802354412557107995659778977023135629162836231924608435367923790699903592642435307325091233859874098071817720776267243609574326265545450275),
     (366966, 446,
      56873484808312160068515623185942349371406610912717529274479002347052767513440788319267675238234183350901362944792715109319106005368382871098,
      6481810534589769413234860048815856196299893781601698303941954783062407564220476813810446561873033331729312898565902646082938630704261464476))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 225 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_233_240 (i : ℕ) (hi : 233 ≤ i) (hi' : i ≤ 240)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((986631, 446,
      177062222863067616458771607514133120996358058800001785034100111235811666259732907172619834460154946353894934008818880299742229262798530087364,
      215501430448305570999457493983645134089639175366620821344645446979577133437399810124884049872020695916634440537161108548819044856824226678752),
     (366975, 448,
      120391308751980313552317675276930053094737505544846447674209725011614092222230264681266366921335102914119422841013075811647666703627303724556,
      404073675866584274566584047653781379682861084619870786926158520591942594734420580836784174742429527408845440795150332400019744601399075627698)),
    ((245820, 450,
      901222110491679959177313061898036277790317606175490001272246017410416388979671965672640688287835035039941251155107373923669029198069789132047,
      1542953896765653832913921953399302630116406760250348035658705746144489829101696031378017447931490661107989974704732339994555046557553837494559),
     (366696, 450,
      1260160557750525321670834353026577792705579371699959468698401764132838068932853738080053298650410965059599031667738247314937385183524180921705,
      85981623477025329806732296459844167792241319175275582006904814252599621953924596959616547239082195179804070734446153877851077555254449477127)),
    ((1007691, 450,
      323057383169226324156687482277774253844818836902502487972210030401896633339059457773015599022200538051338190966202748062086896949507325989782,
      1410193262559364308244167680121615854228113687268605705414910694558229468453891030656279947635884927595483897979445937502276307987269261914722),
     (363759, 452,
      4199069595907863523268375292771403286897121127159660575897065890442333649073570296648797685393430204082952585872803432243464512089757297021230,
      5818621360289805759336305396640843932220851268783183351528362688639868470741086137654431098130606122904150754648652617343065120982484454816026)),
    ((1043910, 452,
      5443692032775538235967085848187425160179067013352130295703335883470928868196892668703267447845792216625542081999325908168243755794788960504050,
      44462891997961387361365992551763351653907098969098926858505348258620043524973961187344988585622128701281493079642677737675400129172007428980101),
     (367917, 454,
      23999507131658977624275760232516379732018112943676789445090653695889559670372195082304695899390855622174725123997503620090702432128715815869850,
      25824114901238278483831810993383536504724140311853720004783014187049185368701953230047176199329098726331338425251422070168986146266970228712768)),
    ((986430, 454,
      46571949534347976471585157457824903670181470090220369214201147361134741633624800827747918182031007830354243920031799597283071793611236896910408,
      30449700774868484341509700684534028710450613924700987472043027843458138049625562417188859680010363202174034221896297137254234621474241942626133),
     (352239, 456,
      63058705626327677629108271607295526827771796149533399505776392036079320003789294334147341091948899893064109408537055858200157681082043894284704,
      16986331974966263751330945639079066332068390875328354461776117718203091814220298868587781859967296763304034859653012272246539491898985755695966)),
    ((975150, 456,
      167343297784210647576757711689169994407017382206060385711189624458628381372010596820275645586197225138010852299734340270125700300322043072853317,
      78688028312388315571467972911775189539954734149505853054580314966805628169972072671314303595755862280192461405736867528802579128741714750425892),
     (350616, 458,
      3549543401249712348163424986924038332017516311805661475962177903722112733112052286174118155178781891743284319349547136628460945707386693063115,
      809647302007818845616611410545435170270056697263013586687466729103219991872570620147432952690258159806500580077901875626019415238898626465786059)),
    ((259893, 460,
      794501417487100522789975410745165748007485213366445503672851826291077152817005610941678049639703821016021266203124899855120830322204908407592166,
      447531797995650121015488816615612730158931061538194610048044882644413919792623618877629132621442394991464254199992239110235067328335123062429752),
     (386550, 460,
      2059532426375318905479903654707515932371402180787252714771824378384393214487022211417696588813375654071829256885114623755863080325442664702368803,
      2007875214150423119909908956202752083141056321151261203063554556716083617314193233794763397374517790642192374390578308509624802524351692975015648)),
    ((1017870, 460,
      831774674409663092483560661171609047950208106856136410353402507563280024504876291796810658171073899097202500017552992251575538154516288210842640,
      6245968807527909508072334235605459477784397346939549299124603181045964493993295051197421536289467230755431033997727044242749350544599029951540095),
     (1454313, 460,
      6457046503978448263542112222435072449702751523271918678376475546099617885464137612038481501241444537438673809859379402293733288651636544524146496,
      5965507628089778908439988011720952734003991977485560694102863857270874038267715784888096981774755100364485306118698372309269089910673991024006004))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 233 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_241_248 (i : ℕ) (hi : 241 ≤ i) (hi' : i ≤ 248)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((3982353, 460,
      5737095938034700489336013906701025602141894751108053997370295135189607656714540595078558497702634730505167294817171989730280838469220251483081181,
      27991917364301341044857813306861127823769030286974111879179945279380425112187722078164905200373383988574076929840476426959424929515921571080340223),
     (1465995, 462,
      7457448934889992764555249537803581461180771401682354499341200516335441702315864056829874560675264189283662901495565402396706752573659707733433568,
      2035510992158800239629527445134900284399440115954077589664624284497013249903980423633237113949755596548175590978395420114417324295384189770939152)),
    ((251532, 466,
      66601244578027499922046144385486089349701207760632091752196355960962986651734699855701745070106081171844196613463920862039159829978927049326520988,
      166631928917193725352715929738894499633872025638634735577337263743480327542615904432696601421124743739734411896422816337144096364817645489757533724),
     (1401570, 464,
      72711641540401642103378411287593369404621039638541037566582955690305056089351220957181868565655051661652267207879439975958535141040812119528384117,
      82822500804820756239732793475105924006717383607812183757325811400294128198433374890390821306729416644477867178046278772896826834284707330931747004)),
    ((1012077, 466,
      40721968211771074620903706868949961114034335486818651670463550381493806924857378466800495362785653281891490546120960514098022670023589043946448141,
      149220724647233870147877422335003603790373199738276446330253817914431255106911999182640925134128323619466835983747453134935139846274672837906824912),
     (357639, 468,
      30106916575774286350796737037628239346884925099535382233137192521580661429009906560893944545949233527123263155839177621891782259975574148881813489,
      146691120932829928912640495255804071184193343285813986711790373417943929091481510760351565796013849274946050498709352200219782421313192978255255706)),
    ((248466, 470,
      798650618631866815274488642733128493623157504563276149510015477684967739399418114980866135409672437571721553850686755021570080794637705135809120726,
      620998928456688415086860377694397025140492178070153298847950158134916782579506045367108834217348314853187479414775084190198325807596940616511507675),
     (366021, 470,
      728085729933480562358407617024689561808670149243078270949142179435024706628020518853641034001766056312948367466503547314918444565123025276452502520,
      242964932664502521012097019692817031991349593171322889895139085576477203020945365598159974166093471733425371203643745472191492274182024595023425432)),
    ((1027341, 470,
      4190214824274889217471785914121033078198080846427876660512065564034421739800947118129832267375602675071219814377489040058074007384598893412765392111,
      8020902110031243366206785287215664299698735650236702099603809424554457631304140926064941827720954443114293493898709841987022427274000003424493265378),
     (372249, 472,
      1655857357633459808170764224032079612950614057244355607798558917984763737311083840759465049274108257263838496215491107844377910915750869236775306178,
      5893682911146890257140093703013485191130057360458751474826479910892366773931338184248893301846199667077988734913454422075833058855211479808945017240)),
    ((979185, 472,
      6869778618985423548072893958468462760563456130308279314514832529719405455073594128531050564582445579883430256884451335910620454013335863139326888212,
      25393627680376114820488148729323719725796670951524739419556843864911707525987514899972968830131468482586536635889720060565169266309924529282344268828),
     (359445, 474,
      26861999834087734944413295917276838881471984358512488443578913699740396810467455845744910397952084282884398114837913958018839683304553500065303516435,
      61139545993357033200121252334671783959657779425244418872327585897564688142098337002374644202517210593020721893810504282198934771969230186213257493432)),
    ((3812958, 472,
      12708318969285454024540655290952983146833166151011790315189434466467433810980983855981093469474981252113285663880158161997431877767423073721318596291,
      160498213981397246456026509406733820566086052554168015391990228495791367873145334712978032707936681077300585124062398994103648142594340043366950014010),
     (356199, 476,
      131211183178375010871747021942751916305612008524336512682160160784904902680271053570836910643317898108933010903561062544219927999379786801355067651845,
      218952829865937812726533307321006778811256759674001145751844215054256025214275705673984929823035304929008170575713526981267478607938702261363111808578)),
    ((952569, 476,
      24225159919210938123341108915896147902723807707147965569043294534300128227650353384986807558108958924793450300092087194337780482958249446352833625166,
      40067563081211295773408066962666528870895447938577760999160165177542346678828280009855438849704719860144270602716016260542579722442738443696689012751),
     (351432, 478,
      185670774034659960964312660468659076711571888177694071619747866863800697443789364658793964137847742720929149309194793338019762215864538853106532060988,
      96577737693026280162650286848425660610406031015268984482203303423078530650875035594708257064787934230774141356532255127610413209613963647324674231564))]
  have len : rows.length = 8 := rfl
  exact verifyBlock_sound 241 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem windows_249_255 (i : ℕ) (hi : 249 ≤ i) (hi' : i ≤ 255)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  let rows : List (Certificate × Certificate) := [
    ((975045, 478,
      161638061444275309870855645676932425601707451583543600009163733946493191913821995067139882897294388480393327307251807918657766253594550247720971920904,
      1149266507600493277609872909849750290639847426876511035196353585573544901924389365318326736442957413586446972225407772398409004665632026220871237292855),
     (358950, 480,
      261043815986365575328099829023422566568367861952520789145160959895905388173149456344905079585925922119387831000636759087102010099186268121418815544632,
      58305516435825762123218765613767371713316780981102440379438661095084115479615973330517648385961067262196937627364859449841689591589497073194086725745)),
    ((246036, 482,
      3652522469991319856156926411830248202077104607129599353832263828158337012631583833669123568467568329671865751974509602801837278881581098901776873943014,
      6973633125732520898100717819747380065001519272752247510267266640708738298511348341155270975939191653696260433359504144666948186857968677693661866467100),
     (1452453, 480,
      6110963153097519583806294484412210278498909245842174257834283875073205638014435439183778601120053612607451226072425455117576785643418499728636524207309,
      15378814795659396071463729210408565852056412316645433141726213881117344935556477186778060075300270485939491076496687711879980799181935928200789292350514)),
    ((968601, 482,
      15775477731261622404575849393373936708497843470209974775858276974763067129040272869597371280343845198366684184631778425394000141727683701568045871924596,
      40706029401585343934792818606339118523717967825643280434525071216895473647298855473565902577409511977684035564554619420118388178216143982533712941009023),
     (1408041, 482,
      21085131438002721933975455175091210582234803626326744654598922945521407777440509267082513038556687861810846692798145851003510208211655849135536914721625,
      66227537988683862553922279947231453873962725486732308704531368941326669263666589086483044564605863695521062230663298089237219289570945674093372115506480)),
    ((1039839, 484,
      56943564522028692366754801778782353485572103519680473936052575317896856816156771788213237954379040428956804386641055758753200481065604122376728503741908,
      167477833264642346531381579940308069603374512349962932766881234416279517684918073492108997673614871777516610023726582464408273379363900787354424576430386),
     (1452525, 484,
      122895933034670123946359712594518297120374125647901610362785084021588274880630025289869003378295500942630481318754895233058716018502399288055024417766301,
      180723793951154279689690507906119887383154815998481340587842311404702033178511474980554384206822338323006287793763055151530544724352908342698325636280722)),
    ((244263, 488,
      342468869324964655825611105344184146946450438572423484509467475368397764410317140200939772872482332952022471183191748508727020033542827243344096134578346,
      693159357326325998056461571183265313843790697282906991928448535339476361113400192209313942612341493368179833917491504882052465456102308878012998409983074),
     (363858, 488,
      454587228785268049462372067434273465377977349917236645500821425000276238205184500124226340262123122384264502208606454773785084859408636578408700039303142,
      443594972835424344053597478331923216423238424448447234247063664096673026526995220420764228869138256437553959115660115226256375269124562816633485910866039)),
    ((255210, 490,
      1031039113172067226990600099483318895533763915914582157838003813517663405060535202572103000573499087991772170415960327238231229653258470159668972638841376,
      1771499094244755631786487237807985948217833868736051804745845156619509183969429446875373565627162833808122517728128600611375010002869253711345582143578392),
     (1407018, 488,
      575075672995951241464588520255220292954216983879645092407233207836539405450598256640466561197398045050691237461213076323058607478394269758755944396994769,
      289370242462158904942181872046063692944406342548232657844118033201075631704844577150071411445698385246294533829260252568607433547662716841152395329280164)),
    ((16667337, 486,
      2573379453301222714730562322800824016625304359678402778053267482298447528110523391921157994163737249247592028569873941137507971354181240534762221846323692,
      6367233255743110648014875740618747842106486431891142489193764459492181663107947985376128973210337758821907237150918702188564540143276184166061317291601797),
     (389715, 492,
      982660110591400905596819282920547407744570161307364193334884163060871236185206073083250443670199003563907440236686082249981872005703862996331064251020619,
      13593788124413621881938079009776113100327075143882904191493470735715331468695657642918247648851391937617103236254379221723741764242882443155945380471817994))]
  have len : rows.length = 7 := rfl
  exact verifyBlock_sound 249 rows (by decide +kernel) i hi (by rw [len]; omega) B hB hB'


private theorem all_windows (i : ℕ) (hi : 4 ≤ i) (hi' : i ≤ 255)
    (B : ℕ) (hB : 2*(1 <<< ((2*i+1)))+1 ≤ B) (hB' : B < 4*(1 <<< ((2*i+1)))) : ∃ p : ℕ, primeNeighbor p ∧ 2*p < B ∧ B < 3*p := by
  by_cases h : i ≤ 11
  · interval_cases i
    · exact window_9 B hB hB'
    · exact window_11 B hB hB'
    · exact window_13 B hB hB'
    · exact window_15 B hB hB'
    · exact window_17 B hB hB'
    · exact window_19 B hB hB'
    · exact window_21 B hB hB'
    · exact window_23 B hB hB'
  by_cases k : i ≤ 15
  · exact windows_12_15 i (by omega) k B hB hB'
  by_cases k : i ≤ 16
  · exact windows_16_16 i (by omega) k B hB hB'
  by_cases k : i ≤ 24
  · exact windows_17_24 i (by omega) k B hB hB'
  by_cases k : i ≤ 32
  · exact windows_25_32 i (by omega) k B hB hB'
  by_cases k : i ≤ 40
  · exact windows_33_40 i (by omega) k B hB hB'
  by_cases k : i ≤ 48
  · exact windows_41_48 i (by omega) k B hB hB'
  by_cases k : i ≤ 56
  · exact windows_49_56 i (by omega) k B hB hB'
  by_cases k : i ≤ 64
  · exact windows_57_64 i (by omega) k B hB hB'
  by_cases k : i ≤ 72
  · exact windows_65_72 i (by omega) k B hB hB'
  by_cases k : i ≤ 80
  · exact windows_73_80 i (by omega) k B hB hB'
  by_cases k : i ≤ 88
  · exact windows_81_88 i (by omega) k B hB hB'
  by_cases k : i ≤ 96
  · exact windows_89_96 i (by omega) k B hB hB'
  by_cases k : i ≤ 104
  · exact windows_97_104 i (by omega) k B hB hB'
  by_cases k : i ≤ 112
  · exact windows_105_112 i (by omega) k B hB hB'
  by_cases k : i ≤ 120
  · exact windows_113_120 i (by omega) k B hB hB'
  by_cases k : i ≤ 128
  · exact windows_121_128 i (by omega) k B hB hB'
  by_cases k : i ≤ 136
  · exact windows_129_136 i (by omega) k B hB hB'
  by_cases k : i ≤ 144
  · exact windows_137_144 i (by omega) k B hB hB'
  by_cases k : i ≤ 152
  · exact windows_145_152 i (by omega) k B hB hB'
  by_cases k : i ≤ 160
  · exact windows_153_160 i (by omega) k B hB hB'
  by_cases k : i ≤ 168
  · exact windows_161_168 i (by omega) k B hB hB'
  by_cases k : i ≤ 176
  · exact windows_169_176 i (by omega) k B hB hB'
  by_cases k : i ≤ 184
  · exact windows_177_184 i (by omega) k B hB hB'
  by_cases k : i ≤ 192
  · exact windows_185_192 i (by omega) k B hB hB'
  by_cases k : i ≤ 200
  · exact windows_193_200 i (by omega) k B hB hB'
  by_cases k : i ≤ 208
  · exact windows_201_208 i (by omega) k B hB hB'
  by_cases k : i ≤ 216
  · exact windows_209_216 i (by omega) k B hB hB'
  by_cases k : i ≤ 224
  · exact windows_217_224 i (by omega) k B hB hB'
  by_cases k : i ≤ 232
  · exact windows_225_232 i (by omega) k B hB hB'
  by_cases k : i ≤ 240
  · exact windows_233_240 i (by omega) k B hB hB'
  by_cases k : i ≤ 248
  · exact windows_241_248 i (by omega) k B hB hB'
  exact windows_249_255 i (by omega) hi' B hB hB'


/-- Largest denominator at most three times the dyadic scale. -/
def H1 : Prop :=
  ∀ e B : ℕ, 512 < e → Odd e → B ≤ 3*2^e →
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
  ∀ e B : ℕ, 512 < e → Odd e → 3*2^e < B →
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

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1.H2 := by
  intro lower upper e he hodd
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
  obtain ⟨i, hi⟩ := hodd
  have hindex : e = 2*i+1 := by omega
  by_cases hsmall : e ≤ 512
  · by_cases he' : e < 9
    · have hh : e = 1 ∨ e = 3 ∨ e = 5 ∨ e = 7 := by omega
      rcases hh with rfl | rfl | rfl | rfl
      · exact hplus (by norm_num)
      · exact hplus (by norm_num)
      · exact takes_pair (window_5 B hB hB')
      · exact hplus (by norm_num)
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
    have hOdd : Odd e := ⟨i,hi⟩
    have heq := natural_sum_eq R hpos hs
    by_cases hcut : B ≤ 3*q
    · exact lower e B (by omega) hOdd hcut hB hB' hminus hplus hno R hbounds hm hp hBR gap heq
    · exact upper e B (by omega) hOdd (by omega) hB hB' hminus hplus hno R hbounds hm hp hBR gap heq


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1
