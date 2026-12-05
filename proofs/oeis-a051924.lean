import OMAStatements.S_oeis_a051924
open Finset Nat

/-!
McIntosh gives the binomial congruence for the composite witness 16843² in
*On the converse of Wolstenholme's Theorem*, Acta Arith. 71 (1995), § 4, p. 385.
https://matwbn.icm.edu.pl/ksiazki/aa/aa71/aa7144.pdf
Here a modular-product certificate verifies the congruence at 16843, and a
product identity lifts it to 16843². The identity for A051924 then gives
the counterexample to Detlefs' conjecture.
-/

open Finset

namespace A051924

private def central (q : ℕ) := (q + (q - 1)).choose (q - 1)

private lemma choose_product (q : ℕ) :
    (∏ k ∈ Ico 1 q, k) * central q = ∏ k ∈ Ico 1 q, (q + k) := by
  have shift (f : ℕ → ℕ) :
      (∏ k ∈ Ico 1 q, f k) = ∏ i ∈ range (q - 1), f (i + 1) := by
    refine prod_bij' (fun k _ ↦ k - 1) (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Ico, mem_range]
      omega
    · simp only [mem_Ico, mem_range]
      omega
    · simp only [mem_Ico]
      omega
    · omega
    · intro k hk
      rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1]
  rw [shift, shift, ← factorial_eq_prod_range_add_one, central,
    ← ascFactorial_eq_factorial_mul_choose, ascFactorial_eq_prod_range]
  exact prod_congr rfl fun i _ ↦ by omega

private def productLoop (m start : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | i + 1 => (productLoop m start i * (start + i)) % m

private lemma productLoop_cast (m start count : ℕ) :
    (productLoop m start count : ZMod m) =
      ∏ i ∈ range count, ((start + i : ℕ) : ZMod m) := by
  induction count with
  | zero => simp [productLoop, ZMod.natCast_mod]
  | succ i ih => rw [productLoop, ZMod.natCast_mod, cast_mul, ih, prod_range_succ]

-- Split the modular product to keep kernel reduction shallow.
private def productBlocks (m start count : ℕ) : ℕ → ℕ
  | 0 => productLoop m start count
  | fuel + 1 =>
    let k := count / 2
    (productBlocks m start k fuel * productBlocks m (start + k) (count - k) fuel) % m

private lemma productBlocks_cast (m start count fuel : ℕ) :
    (productBlocks m start count fuel : ZMod m) =
      ∏ i ∈ range count, ((start + i : ℕ) : ZMod m) := by
  induction fuel generalizing start count with
  | zero => exact productLoop_cast m start count
  | succ fuel ih =>
    let k := count / 2
    have hk : k + (count - k) = count := add_sub_of_le (div_le_self ..)
    conv_rhs => rw [← hk, prod_range_add]
    simp only [productBlocks, ZMod.natCast_mod, cast_mul, ih]
    simp only [k, add_assoc]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 0 in
private lemma numericCertificate :
    productBlocks (16843 ^ 4) (16843 + 1) (16843 - 1) 8 =
      productBlocks (16843 ^ 4) 1 (16843 - 1) 8 := by
  decide +kernel

private lemma prime16843 : Nat.Prime 16843 := by norm_num

private lemma numeric : (central 16843 : ZMod (16843 ^ 4)) = 1 := by
  have hleft := productBlocks_cast (16843 ^ 4) (16843 + 1) (16843 - 1) 8
  have hright := productBlocks_cast (16843 ^ 4) 1 (16843 - 1) 8
  have hprod := hleft.symm.trans ((congrArg (fun x : ℕ ↦ (x : ZMod (16843 ^ 4)))
    numericCertificate).trans hright)
  have h := ascFactorial_eq_factorial_mul_choose 16843 (16843 - 1)
  have hu : IsUnit (((16843 - 1).factorial : ℕ) : ZMod (16843 ^ 4)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow prime16843 (by decide),
      prime16843.dvd_factorial]
    decide
  apply hu.mul_left_cancel
  simp only [mul_one]
  rw [← cast_mul, central, ← h, ascFactorial_eq_prod_range,
    factorial_eq_prod_range_add_one, cast_prod, cast_prod]
  simpa only [add_comm 1] using hprod

private lemma multiples_product (p q : ℕ) (hp : 0 < p) :
    (∏ k ∈ (Ico 1 (p * p)).filter (fun k ↦ p ∣ k), (p * q + k)) =
      p ^ (Ico 1 p).card * ∏ j ∈ Ico 1 p, (q + j) := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_nbij' (fun k ↦ k / p) (fun j ↦ p * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk ⊢
    obtain ⟨⟨hklo, hkhi⟩, hkdiv⟩ := hk
    have he := Nat.mul_div_cancel_left' hkdiv
    constructor
    · exact Nat.pos_of_ne_zero fun hz ↦ by
        rw [hz, Nat.mul_zero] at he
        omega
    · apply (Nat.mul_lt_mul_left hp).mp
      simpa only [he] using hkhi
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj ⊢
    exact ⟨⟨Nat.mul_pos hp (by omega), (Nat.mul_lt_mul_left hp).mpr hj.2⟩,
      dvd_mul_right p j⟩
  · intro k hk
    exact Nat.mul_div_cancel_left' (Finset.mem_filter.mp hk).2
  · intro j _
    exact Nat.mul_div_cancel_left j hp
  · intro k hk
    rw [Nat.mul_add, Nat.mul_div_cancel_left' (Finset.mem_filter.mp hk).2]

-- Pair each index coprime to p with its reflection about (p * p) / 2.
private lemma paired_product (p : ℕ) (hodd : Odd p) :
    (∏ k ∈ (Ico 1 (p * p)).filter (fun k ↦ ¬ p ∣ k),
      ((p * p + k : ℕ) : ZMod (p ^ 4))) =
    ∏ k ∈ (Ico 1 (p * p)).filter (fun k ↦ ¬ p ∣ k), (k : ZMod (p ^ 4)) := by
  let q := p * p
  let S := (Ico 1 q).filter (fun k ↦ ¬ p ∣ k)
  let L := S.filter fun k ↦ 2 * k < q
  let U := S.filter fun k ↦ ¬ (2 * k < q)
  have hqodd : Odd q := hodd.mul hodd
  have hreflect (k : ℕ) (hk : k ∈ S) : q - k ∈ S := by
    simp only [S, mem_filter, mem_Ico] at hk ⊢
    refine ⟨⟨by omega, by omega⟩, fun hd ↦ hk.2 ?_⟩
    have hsum : p ∣ q - k + k := by
      rw [Nat.sub_add_cancel (by omega : k ≤ q)]
      exact dvd_mul_right p p
    exact (Nat.dvd_add_iff_right hd).mpr hsum
  have hswap (f : ℕ → ZMod (p ^ 4)) :
      (∏ k ∈ U, f k) = ∏ k ∈ L, f (q - k) := by
    refine prod_nbij' (q - ·) (q - ·) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have ⟨hks, hkhalf⟩ := mem_filter.mp hk
      have hklt := (mem_Ico.mp (mem_filter.mp hks).1).2
      obtain ⟨t, ht⟩ := hqodd
      exact mem_filter.mpr ⟨hreflect k hks, by omega⟩
    · intro k hk
      have ⟨hks, hkhalf⟩ := mem_filter.mp hk
      have hklt := (mem_Ico.mp (mem_filter.mp hks).1).2
      exact mem_filter.mpr ⟨hreflect k hks, by omega⟩
    · intro k hk
      have hklt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
      omega
    · intro k hk
      have hklt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
      omega
    · intro k hk
      have hklt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
      rw [show q - (q - k) = k by omega]
  change (∏ k ∈ S, ((q + k : ℕ) : ZMod (p ^ 4))) = ∏ k ∈ S, (k : ZMod (p ^ 4))
  rw [← prod_filter_mul_prod_filter_not S (fun k ↦ 2 * k < q),
    ← prod_filter_mul_prod_filter_not S (fun k ↦ 2 * k < q) (fun k ↦ (k : ZMod (p ^ 4)))]
  change (∏ k ∈ L, ((q + k : ℕ) : ZMod (p ^ 4))) * (∏ k ∈ U, ((q + k : ℕ) : ZMod (p ^ 4))) =
    (∏ k ∈ L, (k : ZMod (p ^ 4))) * ∏ k ∈ U, (k : ZMod (p ^ 4))
  rw [hswap (fun k ↦ ((q + k : ℕ) : ZMod (p ^ 4))), hswap (fun k ↦ (k : ZMod (p ^ 4))),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk ↦ ?_
  have hklt := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  have hsum : (k : ZMod (p ^ 4)) + ((q - k : ℕ) : ZMod (p ^ 4)) = q := by
    rw [← cast_add, add_sub_of_le (by omega : k ≤ q)]
  have hqzero : (q : ZMod (p ^ 4)) * q = 0 := by
    rw [← cast_mul, show q * q = p ^ 4 by dsimp [q]; ring, ZMod.natCast_self]
  push_cast
  calc
    ((q : ZMod (p ^ 4)) + k) * (q + ((q - k : ℕ) : ZMod (p ^ 4))) =
        (k : ZMod (p ^ 4)) * ((q - k : ℕ) : ZMod (p ^ 4)) +
          q * ((k : ZMod (p ^ 4)) + ((q - k : ℕ) : ZMod (p ^ 4))) + q * q := by ring
    _ = _ := by rw [hsum, hqzero, add_zero, add_zero]

-- Cancel the powers of p in the natural numbers before reducing modulo p^4.
private lemma central_square (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (central (p * p) : ZMod (p ^ 4)) = central p := by
  let q := p * p
  let S := (Ico 1 q).filter (fun k ↦ ¬ p ∣ k)
  let D := ∏ k ∈ Ico 1 p, k
  have hD : 0 < D := by
    exact prod_pos fun k hk ↦ (mem_Ico.mp hk).1
  have h := choose_product q
  rw [← prod_filter_mul_prod_filter_not (Ico 1 q) (fun k ↦ p ∣ k),
    ← prod_filter_mul_prod_filter_not (Ico 1 q) (fun k ↦ p ∣ k) (fun k ↦ q + k)] at h
  have hmult0 := multiples_product p 0 hp.pos
  simp only [mul_zero, zero_add] at hmult0
  rw [hmult0, multiples_product p p hp.pos, ← choose_product p] at h
  change (p ^ (Ico 1 p).card * D * (∏ k ∈ S, k)) * central q =
    p ^ (Ico 1 p).card * (D * central p) * ∏ k ∈ S, (q + k) at h
  have hcancel : (∏ k ∈ S, k) * central q = (∏ k ∈ S, (q + k)) * central p := by
    have hpos : 0 < p ^ (Ico 1 p).card * D :=
      Nat.mul_pos (Nat.pow_pos hp.pos) hD
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      _ = (p ^ (Ico 1 p).card * D * (∏ k ∈ S, k)) * central q := by ac_rfl
      _ = _ := h
      _ = _ := by ac_rfl
  have hz := congrArg (fun x : ℕ ↦ (x : ZMod (p ^ 4))) hcancel
  simp only [cast_mul, cast_prod] at hz
  rw [paired_product p hodd] at hz
  have hu : IsUnit (∏ k ∈ S, (k : ZMod (p ^ 4))) := by
    apply IsUnit.prod_iff.mpr
    intro k hk
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (mem_filter.mp hk).2
  exact hu.mul_left_cancel hz

private lemma sequence_relation (m : ℕ) :
    (2 * m + 1) * OMA.S_oeis_a051924.a (m + 1) =
      (3 * m + 1) * central (m + 1) := by
  have htop : (2 * (m + 1)).choose (m + 1) = 2 * central (m + 1) := by
    simpa only [central, show 2 * (m + 1) - 1 = (m + 1) + (m + 1 - 1) by omega]
      using choose_mul_right (m := 2) (n := m + 1) (by omega)
  have hbot : (2 * m).choose m * (2 * m + 1) = central (m + 1) * (m + 1) := by
    simpa only [central, show m + 1 - 1 = m by omega, show 2 * m + 1 - m = m + 1 by omega,
      show (m + 1) + m = 2 * m + 1 by omega]
      using choose_mul_succ_eq (2 * m) m
  rw [OMA.S_oeis_a051924.a, htop, show 2 * (m + 1) - 2 = 2 * m by omega,
    show m + 1 - 1 = m by omega, Nat.mul_sub_left_distrib,
    mul_comm (2 * m + 1) ((2 * m).choose m), hbot]
  rw [show (2 * m + 1) * (2 * central (m + 1)) =
      (3 * m + 1) * central (m + 1) + central (m + 1) * (m + 1) by ring,
    Nat.add_sub_cancel]

private lemma residue (n modulus : ℕ) (hn : 0 < n)
    (hz : (central n : ZMod modulus) = 1)
    (hu : IsUnit ((2 * (n - 1) + 1 : ℕ) : ZMod modulus))
    (ht : (2 * (n - 1) + 1) * (n + 2) % modulus = (3 * (n - 1) + 1) % modulus)
    (hlt : n + 2 < modulus) :
    OMA.S_oeis_a051924.a n % modulus = n + 2 := by
  obtain ⟨m, rfl⟩ := exists_eq_succ_of_ne_zero hn.ne'
  simp only [succ_eq_add_one, add_sub_cancel] at hz hu ht hlt ⊢
  have hrel := congrArg (fun x : ℕ ↦ (x : ZMod modulus)) (sequence_relation m)
  simp only [cast_mul, hz, mul_one] at hrel
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ht
  rw [cast_mul] at hc
  have h := hu.mul_left_cancel (hrel.trans hc.symm)
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h).trans (mod_eq_of_lt hlt)

private lemma counterexample :
    OMA.S_oeis_a051924.a (16843 * 16843) % (16843 * 16843) ^ 2 =
      16843 * 16843 + 2 := by
  have hm : (16843 * 16843 : ℕ) ^ 2 = 16843 ^ 4 := by decide
  apply residue _ _ (by decide)
  · rw [hm]
    exact (central_square 16843 prime16843 (by decide)).trans numeric
  · rw [hm, ZMod.isUnit_natCast_iff_not_dvd_pow prime16843 (by decide)]
    decide
  · decide
  · decide

end A051924

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051924.main) := by
  intro h
  have hp := ((h (16843 * 16843) (by decide)).mp A051924.counterexample).1
  exact (not_prime_mul (by decide) (by decide)) hp
