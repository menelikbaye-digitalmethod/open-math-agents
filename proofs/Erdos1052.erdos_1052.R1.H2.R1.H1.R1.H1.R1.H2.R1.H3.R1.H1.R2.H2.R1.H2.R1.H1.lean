import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime

/-!
A collision on 5 rules out the residue class 409 modulo 818 at exponent 19.
The first successor chain comes from a factor of `2^409 + 1`.
The second starts with a factor of `3^19 + 1`.
-/

namespace OMA.Erdos1052Residue409

-- The Lucas checker is adapted from the reduction of the repeated-5 branch
-- by @7fff-zip, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.
set_option maxRecDepth 20000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 20000 in
private theorem prime_594023 : Nat.Prime 594023 := by
  refine prime_of_cert 594023 5 [2, 11, 13, 31, 67] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_52859 : Nat.Prime 52859 := by
  refine prime_of_cert 52859 6 [2, 13, 19, 107] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_153701 : Nat.Prime 153701 := by
  refine prime_of_cert 153701 3 [2, 2, 5, 5, 29, 53] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_31267 : Nat.Prime 31267 := by
  refine prime_of_cert 31267 2 [2, 3, 3, 3, 3, 193] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_29390981 : Nat.Prime 29390981 := by
  refine prime_of_cert 29390981 10 [2, 2, 5, 47, 31267] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_31267 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_477572942758053959 : Nat.Prime 477572942758053959 := by
  refine prime_of_cert 477572942758053959 11 [2, 52859, 153701, 29390981] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact prime_52859 | exact prime_153701 | exact prime_29390981 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_176596029450915408652219208387 : Nat.Prime 176596029450915408652219208387 := by
  refine prime_of_cert 176596029450915408652219208387 5 [2, 409, 761, 594023, 477572942758053959] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_594023 | exact prime_477572942758053959 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_729301 : Nat.Prime 729301 := by
  refine prime_of_cert 729301 7 [2, 2, 3, 5, 5, 11, 13, 17] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_55624103 : Nat.Prime 55624103 := by
  refine prime_of_cert 55624103 5 [2, 17, 73, 73, 307] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_76757 : Nat.Prime 76757 := by
  refine prime_of_cert 76757 2 [2, 2, 31, 619] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | norm_num

set_option maxRecDepth 20000 in
private theorem prime_1303947917 : Nat.Prime 1303947917 := by
  refine prime_of_cert 1303947917 2 [2, 2, 31, 137, 76757] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_76757 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_1481112700037870778417029 : Nat.Prime 1481112700037870778417029 := by
  refine prime_of_cert 1481112700037870778417029 2 [2, 2, 7, 729301, 55624103, 1303947917] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_729301 | exact prime_55624103 | exact prime_1303947917 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_26660028600681674011506523 : Nat.Prime 26660028600681674011506523 := by
  refine prime_of_cert 26660028600681674011506523 2 [2, 3, 3, 1481112700037870778417029] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact prime_1481112700037870778417029 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_4905445262525428018117200233 : Nat.Prime 4905445262525428018117200233 := by
  refine prime_of_cert 4905445262525428018117200233 3 [2, 2, 2, 23, 26660028600681674011506523] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_26660028600681674011506523 | norm_num

set_option maxRecDepth 20000 in
private theorem prime_101917 : Nat.Prime 101917 := by
  refine prime_of_cert 101917 5 [2, 2, 3, 3, 19, 149] (by decide) ?_
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | norm_num

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

private theorem impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 19)
    (hres : padicValNat 2 n % 818 = 409) : False := by
  have hn0 := hn.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeated p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3 (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨successor, binary, unique, _, _, _, repeated, _⟩ := facts hP hK balance

  have h409 : 176596029450915408652219208387 ∣ 1 + 2 ^ (padicValNat 2 n) :=
    (by decide +kernel : 176596029450915408652219208387 ∣ 1 + 2 ^ (409 : ℕ)).trans
      (one_add_pow_dvd_of_odd_mul hres)
  have hBinary := binary 176596029450915408652219208387 prime_176596029450915408652219208387 (by decide) (by decide) (by
    simpa only [add_comm] using h409)
  have hIntermediate := successor 4905445262525428018117200233 prime_4905445262525428018117200233 (by decide) (by decide)
    176596029450915408652219208387 hBinary (by decide +kernel)
  have h139 := successor 139 (by norm_num) (by decide) (by decide)
    4905445262525428018117200233 hIntermediate (by decide +kernel)

  have hTernary := repeated 101917 prime_101917 (by decide) (by decide) (by decide +kernel)
  have h389 := successor 389 (by norm_num) (by decide) (by decide) 101917 hTernary (by decide)
  exact (by decide : (139 : ℕ) ≠ 389)
    (unique 5 (by norm_num) (by decide) (by decide) 139 h139 389 h389 (by decide) (by decide))

end OMA.Erdos1052Residue409

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hrepeat he _ _ _ _ _ hres
  exact (OMA.Erdos1052Residue409.impossible hn hrepeat he hres).elim
