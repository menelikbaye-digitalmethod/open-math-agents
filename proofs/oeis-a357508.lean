import OMAStatements.S_oeis_a357508

/-! Peter Bala's binomial supercongruence. Claude Opus 5.5 formalized the factorial
decomposition and assembly. Codex derived the proof and formalized the modular
estimate by pairing unit representatives with their negatives. -/

/-! Exact factorial block identities for the A357508 supercongruence. -/

namespace A357508Blocks

open Finset

def unitBlock (p q b : ℕ) : ℕ := ∏ i ∈ (Finset.Icc 1 q).filter (fun i => ¬ p ∣ i), (b * q + i)

lemma unitBlock_pos (p q b : ℕ) (_hp : 0 < p) : 0 < unitBlock p q b := by
  unfold unitBlock
  apply Finset.prod_pos
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi
  omega

/-- `(m + n)! = m! * ∏_{i=1}^n (m + i)`. -/
lemma factorial_add_eq (m n : ℕ) : (m + n).factorial = m.factorial * ∏ i ∈ Finset.Icc 1 n, (m + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Nat.add_assoc,
      Nat.factorial_succ]
    ring

/-- Multiples of `p` in `[1, p*N]` contribute `p^N * ∏_{m=1}^N (aN + m)`. -/
lemma step (p N a : ℕ) (hp : 0 < p) :
    ∏ i ∈ Finset.Icc 1 (p * N), (a * (p * N) + i)
      = p ^ N * (∏ m ∈ Finset.Icc 1 N, (a * N + m)) * unitBlock p (p * N) a := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * N)) (fun i => p ∣ i)]
  unfold unitBlock
  congr 1
  have himg : (Finset.Icc 1 (p * N)).filter (fun i => p ∣ i) = (Finset.Icc 1 N).image (fun m => p * m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact Nat.le_of_mul_le_mul_left h2 hp
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [himg, Finset.prod_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  have : ∀ m ∈ Finset.Icc 1 N, a * (p * N) + p * m = p * (a * N + m) := fun m _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- `(k q)! = p^(k N) (k N)! ∏_{j<k} U_j` with `q = p N`. -/
lemma factorial_blocks (p N : ℕ) (hp : 0 < p) (k : ℕ) :
    (k * (p * N)).factorial
      = p ^ (k * N) * (k * N).factorial * ∏ j ∈ Finset.range k, unitBlock p (p * N) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (p * N) = k * (p * N) + p * N by ring, factorial_add_eq, ih, step p N k hp,
      show (k + 1) * N = k * N + N by ring, factorial_add_eq, Finset.prod_range_succ, pow_add]
    ring

theorem binomial_blocks (p N : ℕ) (hp : 0 < p) :
    let q := p * N
    (Nat.choose (4 * q) (2 * q) * unitBlock p q 0 * unitBlock p q 1
        = Nat.choose (4 * N) (2 * N) * unitBlock p q 2 * unitBlock p q 3) ∧
    (Nat.choose (4 * q) q * unitBlock p q 0 = Nat.choose (4 * N) N * unitBlock p q 3) := by
  dsimp only
  have F := factorial_blocks p N hp
  have e4 := F 4
  have e3 := F 3
  have e2 := F 2
  have e1 := F 1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at e4 e3 e2 e1
  set U0 := unitBlock p (p * N) 0
  set U1 := unitBlock p (p * N) 1
  set U2 := unitBlock p (p * N) 2
  set U3 := unitBlock p (p * N) 3
  have hU0 : 0 < U0 := unitBlock_pos p _ 0 hp
  have hU1 : 0 < U1 := unitBlock_pos p _ 1 hp
  have hU2 : 0 < U2 := unitBlock_pos p _ 2 hp
  have hpN : 0 < p ^ N := pow_pos hp _
  have p4 : p ^ (4 * N) = p ^ N * p ^ N * p ^ N * p ^ N := by
    rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have p3 : p ^ (3 * N) = p ^ N * p ^ N * p ^ N := by
    rw [← pow_add, ← pow_add]; ring_nf
  have p2 : p ^ (2 * N) = p ^ N * p ^ N := by
    rw [← pow_add]; ring_nf
  rw [p4] at e4
  rw [p3] at e3
  rw [p2] at e2
  constructor
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * (p * N) ≤ 4 * (p * N) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * N ≤ 4 * N by omega)
    rw [show 4 * (p * N) - 2 * (p * N) = 2 * (p * N) by omega] at h1
    rw [show 4 * N - 2 * N = 2 * N by omega] at h2
    have hf : 0 < (2 * N).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < p ^ N * p ^ N * p ^ N * p ^ N * (2 * N).factorial * (2 * N).factorial * U0 * U1 by positivity)
    calc Nat.choose (4 * (p * N)) (2 * (p * N)) * U0 * U1 *
          (p ^ N * p ^ N * p ^ N * p ^ N * (2 * N).factorial * (2 * N).factorial * U0 * U1)
        = Nat.choose (4 * (p * N)) (2 * (p * N)) * (2 * (p * N)).factorial * (2 * (p * N)).factorial := by
          rw [e2]; ring
      _ = (4 * (p * N)).factorial := h1
      _ = Nat.choose (4 * N) (2 * N) * U2 * U3 *
          (p ^ N * p ^ N * p ^ N * p ^ N * (2 * N).factorial * (2 * N).factorial * U0 * U1) := by
          rw [e4, ← h2]; ring
  · have h1 := Nat.choose_mul_factorial_mul_factorial (show p * N ≤ 4 * (p * N) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show N ≤ 4 * N by omega)
    rw [show 4 * (p * N) - p * N = 3 * (p * N) by omega] at h1
    rw [show 4 * N - N = 3 * N by omega] at h2
    have hf : 0 < N.factorial := Nat.factorial_pos _
    have hf3 : 0 < (3 * N).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < p ^ N * p ^ N * p ^ N * p ^ N * N.factorial * (3 * N).factorial * U0 * U1 * U2 by positivity)
    calc Nat.choose (4 * (p * N)) (p * N) * U0 *
          (p ^ N * p ^ N * p ^ N * p ^ N * N.factorial * (3 * N).factorial * U0 * U1 * U2)
        = Nat.choose (4 * (p * N)) (p * N) * (p * N).factorial * (3 * (p * N)).factorial := by
          rw [e1, e3]; ring
      _ = (4 * (p * N)).factorial := h1
      _ = Nat.choose (4 * N) N * U3 *
          (p ^ N * p ^ N * p ^ N * p ^ N * N.factorial * (3 * N).factorial * U0 * U1 * U2) := by
          rw [e4, ← h2]; ring



/-! ## Final assembly (given block congruences) -/

/-- Verbatim copy of the registered `OMA.S_oeis_a357508.a`. -/
abbrev a := OMA.S_oeis_a357508.a

lemma unitBlock_zero_coprime (p q : ℕ) (hp : p.Prime) : Nat.Coprime (unitBlock p q 0) p := by
  unfold unitBlock
  apply Nat.Coprime.prod_left
  intro i hi
  simp only [Finset.mem_filter] at hi
  simpa using (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hi.2))

lemma unitBlock_zero_isUnit (p q k : ℕ) (hp : p.Prime) :
    IsUnit ((unitBlock p q 0 : ℕ) : ZMod (p ^ k)) :=
  (ZMod.unitOfCoprime _ (Nat.Coprime.pow_right k (unitBlock_zero_coprime p q hp))).isUnit

/-- Level ratios are `1` mod `p^3`, hence `C(4p^s,2p^s) ≡ 6`, `C(4p^s,p^s) ≡ 4` mod `p^3`. -/
lemma central_mod_p3 (p : ℕ) (hp : p.Prime)
    (low : ∀ s b : ℕ, 0 < s → b ≤ 3 →
      ((unitBlock p (p ^ s) b : ℕ) : ZMod (p ^ 3)) = ((unitBlock p (p ^ s) 0 : ℕ) : ZMod (p ^ 3)))
    (s : ℕ) :
    ((Nat.choose (4 * p ^ s) (2 * p ^ s) : ℕ) : ZMod (p ^ 3)) = 6 ∧
    ((Nat.choose (4 * p ^ s) (p ^ s) : ℕ) : ZMod (p ^ 3)) = 4 := by
  induction s with
  | zero => norm_num [Nat.choose]
  | succ s ih =>
    obtain ⟨B1, B2⟩ := binomial_blocks p (p ^ s) hp.pos
    have hq : p * p ^ s = p ^ (s + 1) := by ring
    simp only [hq] at B1 B2
    have u := unitBlock_zero_isUnit p (p ^ (s + 1)) 3 hp
    have l1 := low (s + 1) 1 (by omega) (by omega)
    have l2 := low (s + 1) 2 (by omega) (by omega)
    have l3 := low (s + 1) 3 (by omega) (by omega)
    have C1 := congrArg (fun x : ℕ => (x : ZMod (p ^ 3))) B1
    have C2 := congrArg (fun x : ℕ => (x : ZMod (p ^ 3))) B2
    simp only [Nat.cast_mul, l1, l2, l3] at C1 C2
    constructor
    · rw [← ih.1]
      have := u.mul u
      exact (this.mul_left_inj).mp (by rw [← mul_assoc, ← mul_assoc]; exact C1)
    · rw [← ih.2]
      exact (u.mul_left_inj).mp C2

theorem main_of_blocks (p : ℕ) (hp : p.Prime) (_hp5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    (low : ∀ s b : ℕ, 0 < s → b ≤ 3 →
      ((unitBlock p (p ^ s) b : ℕ) : ZMod (p ^ 3)) = ((unitBlock p (p ^ s) 0 : ℕ) : ZMod (p ^ 3)))
    (high : ∃ T : ZMod (p ^ (3 * r + 3)),
      ((p ^ 3 : ℕ) : ZMod (p ^ (3 * r + 3))) * T = 0 ∧ T * T = 0 ∧
      ((unitBlock p (p ^ r) 1 : ℕ) : ZMod (p ^ (3 * r + 3))) =
        (unitBlock p (p ^ r) 0 : ℕ) * (1 + T) ∧
      ((unitBlock p (p ^ r) 2 : ℕ) : ZMod (p ^ (3 * r + 3))) =
        (unitBlock p (p ^ r) 0 : ℕ) * (1 + 3 * T) ∧
      ((unitBlock p (p ^ r) 3 : ℕ) : ZMod (p ^ (3 * r + 3))) =
        (unitBlock p (p ^ r) 0 : ℕ) * (1 + 6 * T)) :
    a (p ^ r) ≡ a (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 3)] := by
  obtain ⟨T, hpT, hTT, h1, h2, h3⟩ := high
  have hq : p * p ^ (r - 1) = p ^ r := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨B1, B2⟩ := binomial_blocks p (p ^ (r - 1)) hp.pos
  simp only [hq] at B1 B2
  obtain ⟨c2, c1⟩ := central_mod_p3 p hp low (r - 1)
  have hdiv : ((p ^ 3 : ℕ) : ℤ) ∣ 8 * (Nat.choose (4 * p ^ (r - 1)) (2 * p ^ (r - 1)) : ℤ)
      - 12 * (Nat.choose (4 * p ^ (r - 1)) (p ^ (r - 1)) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [c2, c1]; norm_num
  obtain ⟨k, hk⟩ := hdiv
  have u := unitBlock_zero_isUnit p (p ^ r) (3 * r + 3) hp
  have E1 := congrArg (fun x : ℕ => (x : ZMod (p ^ (3 * r + 3)))) B1
  have E2 := congrArg (fun x : ℕ => (x : ZMod (p ^ (3 * r + 3)))) B2
  simp only [Nat.cast_mul] at E1 E2
  rw [h1, h2, h3] at E1
  rw [h3] at E2
  generalize hu0 : ((unitBlock p (p ^ r) 0 : ℕ) : ZMod (p ^ (3 * r + 3))) = u0 at u E1 E2
  generalize hC2q : ((Nat.choose (4 * p ^ r) (2 * p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3))) = C2q at E1
  generalize hC1q : ((Nat.choose (4 * p ^ r) (p ^ r) : ℕ) : ZMod (p ^ (3 * r + 3))) = C1q at E2
  generalize hC2N : ((Nat.choose (4 * p ^ (r - 1)) (2 * p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3))) = C2N at E1
  generalize hC1N : ((Nat.choose (4 * p ^ (r - 1)) (p ^ (r - 1)) : ℕ) : ZMod (p ^ (3 * r + 3))) = C1N at E2
  have F1 : C2q * (1 + T) = C2N * (1 + 9 * T) := by
    have e : (u0 * u0) * (C2q * (1 + T)) = (u0 * u0) * (C2N * (1 + 9 * T)) := by
      linear_combination E1 + (18 : ZMod (p ^ (3 * r + 3))) * C2N * u0 * u0 * hTT
    exact ((u.mul u).mul_right_inj).mp e
  have F2 : C1q = C1N * (1 + 6 * T) := by
    have e : u0 * C1q = u0 * (C1N * (1 + 6 * T)) := by linear_combination E2
    exact (u.mul_right_inj).mp e
  have G1 : C2q = C2N * (1 + 8 * T) := by
    linear_combination (1 - T) * F1 + C2q * hTT - (9 : ZMod (p ^ (3 * r + 3))) * C2N * hTT
  have hk' : (8 : ZMod (p ^ (3 * r + 3))) * C2N - 12 * C1N =
      ((p ^ 3 : ℕ) : ZMod (p ^ (3 * r + 3))) * (k : ZMod (p ^ (3 * r + 3))) := by
    have := congrArg (fun z : ℤ => (z : ZMod (p ^ (3 * r + 3)))) hk
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [← hC2N, ← hC1N]; exact this
  have hz : T * (8 * C2N - 12 * C1N) = 0 := by
    rw [hk', ← mul_assoc, mul_comm T, hpT, zero_mul]
  have key : ((a (p ^ r) : ℤ) : ZMod (p ^ (3 * r + 3))) = ((a (p ^ (r - 1)) : ℤ) : ZMod (p ^ (3 * r + 3))) := by
    unfold a OMA.S_oeis_a357508.a
    push_cast
    rw [hC2q, hC1q, hC2N, hC1N, G1, F2]
    linear_combination hz
  have := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (3 * r + 3))).mp key
  simpa [Nat.cast_pow] using this

end A357508Blocks

open scoped BigOperators

namespace Bala

private theorem prod_quad {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → R) (x : R) (hx : x ^ 3 = 0) :
    2 * (∏ i ∈ s, (1 + x * f i)) =
      2 + 2 * x * (∑ i ∈ s, f i) +
        x ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← mul_assoc, mul_comm (2 : R), mul_assoc, ih]
    linear_combination (f a * ((∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i ^ 2)) * hx

private theorem mul_pow_eq_zero {p a m r : ℕ} [NeZero (p^m)] (hr : r ≤ m)
    (h : m ≤ a + r) (z : ZMod (p^m))
    (hz : ZMod.castHom (pow_dvd_pow p hr) (ZMod (p^r)) z = 0) :
    (p : ZMod (p^m)) ^ a * z = 0 := by
  have hv : (z.val : ZMod (p^m)) = z := by simp [ZMod.natCast_val]
  rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  apply (pow_dvd_pow p h).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ hz

private theorem cast_pow_zero {p m a : ℕ} (h : m ≤ a) :
    (p : ZMod (p^m)) ^ a = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ h

private theorem zmod_hom_inv {m n : ℕ} (h : n ∣ m) (a : ZMod m) (ha : IsUnit a) :
    ZMod.castHom h (ZMod n) a⁻¹ = (ZMod.castHom h (ZMod n) a)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]

private theorem sum_unit_pow_zero {q j : ℕ} [NeZero q] (c : (ZMod q)ˣ)
    (h : IsUnit (1 - (↑c : ZMod q)^j)) :
    (∑ i : (ZMod q)ˣ, (↑i : ZMod q)^j) = 0 := by
  classical
  have he : (∑ i : (ZMod q)ˣ, (↑(c * i) : ZMod q)^j) =
      ∑ i : (ZMod q)ˣ, (↑i : ZMod q)^j := by
    exact Equiv.sum_comp (Equiv.mulLeft c) (fun i : (ZMod q)ˣ => (↑i : ZMod q)^j)
  simp only [Units.val_mul, mul_pow, ← Finset.mul_sum] at he
  apply h.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, he, sub_self]

private theorem small_nondiv {p a : ℕ} (h0 : 0 < a) (h : a < p) : ¬ p ∣ a :=
  fun hd => (not_le_of_gt h) (Nat.le_of_dvd h0 hd)

private theorem not_dvd_15 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ p ∣ 15 := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, hp.dvd_mul]
  exact not_or.mpr ⟨small_nondiv (by decide) (by omega), small_nondiv (by decide) (by omega)⟩

private theorem sum_inv_pow_zero {p r j : ℕ} [NeZero (p^r)] (hp : p.Prime)
    (hr : 0 < r) (h2 : 2 < p) (hj : ¬p ∣ 2^j-1) :
    (∑ i : (ZMod (p^r))ˣ, (↑i⁻¹ : ZMod (p^r)) ^ j) = 0 := by
  have hc := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (small_nondiv (by decide) h2)
  let c : (ZMod (p^r))ˣ := hc.unit
  have he : (↑c : ZMod (p^r)) = 2 := hc.unit_spec
  have hu : IsUnit (1 - (↑c : ZMod (p^r))^j) := by
    have hb := ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hj).neg
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by decide))] at hb
    simpa [he, Nat.cast_pow, neg_sub] using hb
  change (∑ i, (↑((Equiv.inv ((ZMod (p^r))ˣ)) i) : ZMod (p^r))^j) = 0
  rw [Equiv.sum_comp (Equiv.inv ((ZMod (p^r))ˣ)) (fun i => (↑i : ZMod (p^r))^j)]
  exact sum_unit_pow_zero c hu

section Modular

variable {p r m : ℕ} [NeZero (p^r)] [NeZero (p^m)]

private def rep (i : (ZMod (p^r))ˣ) : ℕ := (↑i : ZMod (p^r)).val

private theorem rep_lt (i : (ZMod (p^r))ˣ) : rep i < p^r := ZMod.val_lt _

private theorem rep_not_dvd (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    ¬ p ∣ rep i := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mp
  simp [rep, ZMod.natCast_val, i.isUnit]

private theorem rep_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    rep (-i) = p^r - rep i := by
  have hi : (↑i : ZMod (p^r)) ≠ 0 := by
    intro hz
    exact rep_not_dvd hp hr i (by simp [rep, hz])
  have : NeZero (↑i : ZMod (p^r)) := ⟨hi⟩
  simp only [rep, Units.val_neg, ZMod.val_neg_of_ne_zero]

private def lift (i : (ZMod (p^r))ˣ) : ZMod (p^m) := rep i

private def Q (p r m : ℕ) : ZMod (p^m) := (p : ZMod (p^m)) ^ r

omit [NeZero (p^m)] in
private theorem lift_unit (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (i : (ZMod (p^r))ˣ) : IsUnit (lift i : ZMod (p^m)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr (rep_not_dvd hp hr i)

omit [NeZero (p^m)] in
private theorem lift_add_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    lift i + lift (-i) = Q p r m := by
  rw [lift, lift, Q, ← Nat.cast_pow, ← Nat.cast_add, rep_neg hp hr]
  congr 1
  have := rep_lt i
  omega

private def D (i : (ZMod (p^r))ˣ) : ZMod (p^m) := (lift i * lift (-i))⁻¹

omit [NeZero (p^m)] in
private theorem red_lift (hrm : r ≤ m) (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (lift i : ZMod (p^m)) = ↑i := by
  simp [lift, rep, ZMod.natCast_val]

omit [NeZero (p^m)] in
private theorem red_D (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (hrm : r ≤ m)
    (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (D i : ZMod (p^m)) =
      -((↑i⁻¹ : ZMod (p^r))^2) := by
  rw [D, zmod_hom_inv _ _ ((lift_unit hp hr hm i).mul (lift_unit hp hr hm (-i)))]
  rw [map_mul, red_lift hrm i, red_lift hrm (-i), Units.val_neg]
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    _ = ((↑i : ZMod (p^r)) * ↑i⁻¹)^2 := by ring
    _ = 1 := by simp

omit [NeZero (p^m)] in
private theorem red_sum_D (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (hm : 0 < m)
    (hrm : r ≤ m) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))) = 0 := by
  rw [map_sum]
  simp_rw [red_D hp hr hm hrm]
  rw [Finset.sum_neg_distrib, sum_inv_pow_zero hp hr (by omega) (j:=2), neg_zero]
  exact small_nondiv (by decide) (by omega)

omit [NeZero (p^m)] in
private theorem red_sum_D_sq (hp : p.Prime) (h7 : 7 ≤ p) (hr : 0 < r) (hm : 0 < m)
    (hrm : r ≤ m) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))^2) = 0 := by
  rw [map_sum]
  simp_rw [map_pow, red_D hp hr hm hrm, neg_sq, ← pow_mul]
  exact sum_inv_pow_zero hp hr (by omega) (j:=4) (not_dvd_15 hp h7)

private def B (p r m b : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  ∏ i : (ZMod (p^r))ˣ, (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)

omit [NeZero (p^m)] in
private theorem pairing (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    B p r m b ^ 2 = ∏ i : (ZMod (p^r))ˣ, (1 + ((b*(b+1) : ℕ) : ZMod (p^m)) * Q p r m ^ 2 * D i) := by
  classical
  let f : (ZMod (p^r))ˣ → ZMod (p^m) := fun i =>
    1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹
  have hf : (∏ i, f (-i)) = ∏ i, f i := Equiv.prod_comp (Equiv.neg ((ZMod (p^r))ˣ)) f
  change (∏ i, f i)^2 = _
  calc
    _ = (∏ i, f i) * (∏ i, f (-i)) := by rw [hf, pow_two]
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      let z : ZMod (p^m) := lift i
      let w : ZMod (p^m) := lift (-i)
      have hz := lift_unit (m := m) hp hr hm i
      have hw := lift_unit (m := m) hp hr hm (-i)
      have h1 : z⁻¹ * z = 1 := ZMod.inv_mul_of_unit _ hz
      have h2 : w⁻¹ * w = 1 := ZMod.inv_mul_of_unit _ hw
      have h3 : (z*w)⁻¹ * (z*w) = 1 := ZMod.inv_mul_of_unit _ (hz.mul hw)
      have h4 : z + w = Q p r m := lift_add_neg hp hr i
      apply (hz.mul hw).mul_right_cancel
      change (1 + (b : ZMod (p^m)) * Q p r m * z⁻¹) *
        (1 + (b : ZMod (p^m)) * Q p r m * w⁻¹) * (z*w) =
        (1 + ((b*(b+1) : ℕ) : ZMod (p^m))*Q p r m^2*(z*w)⁻¹) * (z*w)
      push_cast
      calc
        _ = ((1 + (b : ZMod (p^m)) * Q p r m * z⁻¹)*z) *
            ((1 + (b : ZMod (p^m)) * Q p r m * w⁻¹)*w) := by ring
        _ = (z + (b : ZMod (p^m))*Q p r m) * (w + b*Q p r m) := by
          have hz' : (1 + (b : ZMod (p^m))*Q p r m*z⁻¹)*z =
              z+(b : ZMod (p^m))*Q p r m := by
            rw [add_mul, one_mul, mul_assoc, h1, mul_one]
          have hw' : (1 + (b : ZMod (p^m))*Q p r m*w⁻¹)*w =
              w+(b : ZMod (p^m))*Q p r m := by
            rw [add_mul, one_mul, mul_assoc, h2, mul_one]
          rw [hz',hw']
        _ = _ := by
          linear_combination
            (b : ZMod (p^m))*Q p r m * h4 -
            (b : ZMod (p^m))*(b+1)*Q p r m^2 * h3


private def primeRed (p m : ℕ) (hm : 0 < m) : ZMod (p^m) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hm.ne') _

private theorem unit_of_primeRed (hp : p.Prime) (hm : 0 < m) (v : ZMod (p^m))
    (hv : primeRed p m hm v ≠ 0) : IsUnit v := by
  have hc : (v.val : ZMod (p^m)) = v := by simp [ZMod.natCast_val]
  rw [← hc]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr
  intro hd
  apply hv
  rw [← hc, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

omit [NeZero (p^r)] [NeZero (p^m)] in
private theorem primeRed_Q (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (Q p r m) = 0 := by
  simp [Q, zero_pow hr.ne']

omit [NeZero (p^m)] in
private theorem primeRed_B (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    primeRed p m hm (B p r m b) = 1 := by
  simp [B, map_prod, primeRed_Q hr hm]

private theorem root_unique (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m)
    (v w : ZMod (p^m)) (hv : primeRed p m hm v = 1) (hw : primeRed p m hm w = 1)
    (he : v^2 = w^2) : v = w := by
  have hu : IsUnit (v+w) := unit_of_primeRed hp hm _ (by
    rw [map_add, hv, hw, one_add_one_eq_two]
    intro he
    exact small_nondiv (a := 2) (by decide) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  apply hu.mul_right_cancel
  linear_combination he

private def T (p r m : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  Q p r m ^ 2 * ∑ i : (ZMod (p^r))ˣ, D i

omit [NeZero (p^m)] in
private theorem primeRed_T (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (T p r m) = 0 := by
  simp [T, primeRed_Q hr hm]

private theorem linear_block (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hrm : r ≤ m) (hm6 : m ≤ 6*r)
    (hsmall : m ≤ 4*r ∨ (7 ≤ p ∧ m ≤ 5*r)) (b t : ℕ) (hbt : b*(b+1) = 2*t) :
    B p r m b = 1 + (t : ZMod (p^m))*T p r m := by
  have hm : 0 < m := by omega
  let R := ZMod (p^m)
  let s₁ : R := ∑ i : (ZMod (p^r))ˣ, D i
  let s₂ : R := ∑ i : (ZMod (p^r))ˣ, (D i : R)^2
  let x : R := ((b*(b+1) : ℕ) : R)*Q p r m^2
  have hx : x^3 = 0 := by
    have hz : Q p r m ^ 6 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    dsimp [x]
    rw [mul_pow, ← pow_mul]
    norm_num [hz]
  have he4 : x^2 = (((b*(b+1) : ℕ) : R)^2) * (p : R)^(4*r) := by
    dsimp [x, Q]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [show r*(2*2) = 4*r by omega]
  have hred : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) s₁ = 0 :=
    red_sum_D hp h5 hr hm hrm
  have hquad : x^2*(s₁^2-s₂) = 0 := by
    rw [he4, mul_assoc]
    rcases hsmall with h4 | ⟨h7,h5r⟩
    · rw [cast_pow_zero h4, zero_mul, mul_zero]
    · have hzero := mul_pow_eq_zero hrm (a := 4*r) (by omega : m ≤ 4*r+r) (s₁^2-s₂) (by
        rw [map_sub, map_pow, hred, red_sum_D_sq hp h7 hr hm hrm]
        simp)
      rw [hzero, mul_zero]
  have hT : T p r m ^ 2 = 0 := by
    change (Q p r m^2*s₁)^2 = 0
    rw [mul_pow, Q, ← pow_mul, ← pow_mul]
    have hzero := mul_pow_eq_zero hrm (a := r*(2*2)) (by omega : m ≤ r*(2*2)+r) (s₁^2) (by
      rw [map_pow, hred]; simp)
    exact hzero
  apply root_unique hp h5 hm _ _ (primeRed_B hr hm b)
  · simp [primeRed_T hr hm]
  · have he := prod_quad Finset.univ (D (p := p) (r := r) (m := m)) x hx
    change 2 * (∏ i : (ZMod (p^r))ˣ, (1 + x*D i)) =
      2 + 2*x*s₁ + x^2*(s₁^2-s₂) at he
    rw [hquad, add_zero, ← pairing hp hr hm b] at he
    have hu : IsUnit (2 : R) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp hm).mpr
        (small_nondiv (a := 2) (by decide) (by omega))
    apply hu.mul_left_cancel
    rw [he]
    have hx' : x*s₁ = 2*(t : R)*T p r m := by
      dsimp [x, T, s₁]
      rw [hbt, Nat.cast_mul]
      ring
    have hxe : 2*x*s₁ = 2*(2*(t : R)*T p r m) := by rw [mul_assoc, hx']
    rw [hxe]
    linear_combination -(2 : R)*(t : R)^2 * hT

private theorem B_mod_cube (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (b : ℕ)
    [NeZero (p^3)] : B p r 3 b = 1 := by
  have hm : 0 < (3 : ℕ) := by decide
  by_cases h : r = 1
  · subst r
    have hbt : 2 ∣ b*(b+1) := by
      by_cases hb : b % 2 = 0
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hb) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    obtain ⟨t,ht⟩ := hbt
    rw [linear_block hp h5 hr (by decide) (by decide) (Or.inl (by decide)) b t ht]
    have hv : T p 1 3 = 0 := by
      change Q p 1 3 ^ 2 * _ = 0
      rw [Q, ← pow_mul]
      exact mul_pow_eq_zero (by decide : 1 ≤ 3) (by decide : 3 ≤ 1*2+1) _ (red_sum_D hp h5 hr hm (by decide))
    rw [hv,mul_zero,add_zero]
  · apply root_unique hp h5 hm _ _ (primeRed_B hr hm b) (map_one _)
    rw [pairing hp hr hm b]
    have hz : Q p r 3 ^ 2 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    simp [hz]

private theorem rep_product {R : Type*} [CommMonoid R] (hp : p.Prime) (hr : 0 < r)
    (g : ℕ → R) :
    (∏ i : (ZMod (p^r))ˣ, g (rep i)) =
      ∏ j ∈ (Finset.Icc 1 (p^r)).filter (fun j => ¬p ∣ j), g j := by
  classical
  apply Finset.prod_bij (fun i _ => rep i)
  · intro i _
    have h := rep_not_dvd hp hr i
    have hpos : 0 < rep i := by
      by_contra! hn
      apply h
      simp [show rep i = 0 by omega]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, (rep_lt i).le⟩, h⟩
  · intro i _ j _ he
    apply Units.ext
    have hc := congrArg (fun k : ℕ => (k : ZMod (p^r))) he
    simpa [rep, ZMod.natCast_val] using hc
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hlt : j < p^r := by
      refine lt_of_le_of_ne hj.1.2 ?_
      intro he
      exact hj.2 (he ▸ dvd_pow_self p hr.ne')
    let v : IsUnit (j : ZMod (p^r)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hj.2
    refine ⟨v.unit, Finset.mem_univ _, ?_⟩
    rw [rep, v.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · intro i _
    rfl

omit [NeZero (p^m)] in
private theorem rawBlock_eq (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    (A357508Blocks.unitBlock p (p^r) b : ZMod (p^m)) =
      (A357508Blocks.unitBlock p (p^r) 0 : ZMod (p^m)) * B p r m b := by
  rw [A357508Blocks.unitBlock, A357508Blocks.unitBlock, Nat.cast_prod, Nat.cast_prod]
  rw [← rep_product hp hr, ← rep_product hp hr]
  rw [B, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : lift i * (lift i)⁻¹ = (1 : ZMod (p^m)) :=
    ZMod.mul_inv_of_unit _ (lift_unit hp hr hm i)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zero_mul, zero_add]
  change (b : ZMod (p^m)) * Q p r m + lift i =
    lift i * (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)
  calc
    _ = lift i + ((b : ZMod (p^m)) * Q p r m)*(lift i * (lift i)⁻¹) := by rw [h]; ring
    _ = _ := by ring

end Modular

theorem block_low {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (r b : ℕ) (hr : 0 < r) :
    (A357508Blocks.unitBlock p (p^r) b : ZMod (p^3)) = (A357508Blocks.unitBlock p (p^r) 0 : ZMod (p^3)) := by
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rawBlock_eq hp hr (m := 3) (by decide) b, B_mod_cube hp h5 hr b, mul_one]

theorem block_high {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    (hedge : 7 ≤ p ∨ 3 ≤ r) :
    ∃ t : ZMod (p^(3*r+3)), (((p^3 : ℕ) : ZMod (p^(3*r+3))) * t = 0) ∧ t*t = 0 ∧
    (A357508Blocks.unitBlock p (p^r) 1 : ZMod (p^(3*r+3))) = (A357508Blocks.unitBlock p (p^r) 0 : ZMod (p^(3*r+3))) * (1+t) ∧
    (A357508Blocks.unitBlock p (p^r) 2 : ZMod (p^(3*r+3))) = (A357508Blocks.unitBlock p (p^r) 0 : ZMod (p^(3*r+3))) * (1+3*t) ∧
    (A357508Blocks.unitBlock p (p^r) 3 : ZMod (p^(3*r+3))) = (A357508Blocks.unitBlock p (p^r) 0 : ZMod (p^(3*r+3))) * (1+6*t) := by
  let m := 3*r+3
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpos : 0 < r := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have hrm : r ≤ m := by dsimp [m]; omega
  have hm6 : m ≤ 6*r := by dsimp [m]; omega
  have hsmall : m ≤ 4*r ∨ (7 ≤ p ∧ m ≤ 5*r) := by
    dsimp [m]
    omega
  refine ⟨T p r m, ?_, ?_, ?_, ?_, ?_⟩
  · change ((p^3 : ℕ) : ZMod (p^m)) * (Q p r m ^ 2 * _) = 0
    rw [Nat.cast_pow, ← mul_assoc, Q, ← pow_mul, ← pow_add]
    exact mul_pow_eq_zero hrm (by dsimp [m]; omega) _ (red_sum_D hp h5 hpos hm hrm)
  · rw [← pow_two]
    change (Q p r m ^ 2 * _) ^ 2 = 0
    rw [mul_pow, Q, ← pow_mul, ← pow_mul]
    apply mul_pow_eq_zero hrm (by dsimp [m]; omega)
    rw [map_pow, red_sum_D hp h5 hpos hm hrm]
    simp
  · rw [rawBlock_eq hp hpos hm 1, linear_block hp h5 hpos hrm hm6 hsmall 1 1 rfl]
    norm_num
  · rw [rawBlock_eq hp hpos hm 2, linear_block hp h5 hpos hrm hm6 hsmall 2 3 rfl]
    norm_num
  · rw [rawBlock_eq hp hpos hm 3, linear_block hp h5 hpos hrm hm6 hsmall 3 6 rfl]
    norm_num


end Bala

set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357508.main := by
  intro p hp hp5 r hr
  by_cases h : 7 ≤ p ∨ 3 ≤ r
  · exact A357508Blocks.main_of_blocks p hp hp5 r hr
      (fun s b hs _ => Bala.block_low hp hp5 s b hs) (Bala.block_high hp hp5 r hr h)
  · have h6 : p ≠ 6 := fun he => (by decide : ¬Nat.Prime 6) (he ▸ hp)
    have h5 : p = 5 := by omega
    have h2 : r = 2 := by omega
    subst p
    subst r
    decide +kernel
