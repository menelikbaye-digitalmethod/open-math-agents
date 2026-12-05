import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @petecurran

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2

/- Write e for the exponent of 23, a for the exponent of 2, and t for the
number of factors of 2 in e. In a fixed layer t the factor 1 + 23^(2^t)
is known independently of n. Twelve layers below are impossible by explicit
prime-divisor chains. Also, every odd prime divisor of a exceeds 131. What remains is local boundedness for each surviving
layer and a bound when a and t both grow. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one five_dvd_two_pow_add_one prime_dvd_prime_pow)

-- The Lucas certificate checker and repeated-squaring lemma are adapted from @7fff-zip.
set_option maxRecDepth 12000 in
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

private theorem square_residue23 (p k : ℕ) :
    23 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (23 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      23 ^ (2 ^ (k + 1)) % p = ((23 ^ (2 ^ k) % p) * (23 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

set_option maxRecDepth 15000 in
private theorem prime_3029763883009 : Nat.Prime 3029763883009 := by
  apply prime_of_cert 3029763883009 7 (List.replicate 26 2 ++ [3] ++ [101] ++ [149]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 101, 149] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_3221225473 : Nat.Prime 3221225473 := by
  apply prime_of_cert 3221225473 5 (List.replicate 30 2 ++ [3]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_19378892439553 : Nat.Prime 19378892439553 := by
  apply prime_of_cert 19378892439553 5 (List.replicate 37 2 ++ [3] ++ [47]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 47] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_39582418599937 : Nat.Prime 39582418599937 := by
  apply prime_of_cert 39582418599937 5 (List.replicate 42 2 ++ [3, 3]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_1048573 : Nat.Prime 1048573 := by
  apply prime_of_cert 1048573 2 ([2, 2] ++ [3, 3, 3] ++ [7] ++ [19] ++ [73]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 7, 19, 73] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_121418461963 : Nat.Prime 121418461963 := by
  apply prime_of_cert 121418461963 5 ([2] ++ [3, 3] ++ [7] ++ [919] ++ [1048573]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 7, 919, 1048573] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_1048573
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  apply prime_of_cert 6597069766657 5 (List.replicate 41 2 ++ [3]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_46004029 : Nat.Prime 46004029 := by
  apply prime_of_cert 46004029 2 ([2, 2] ++ [3] ++ [7] ++ [257] ++ [2131]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 7, 257, 2131] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_180143985094819841 : Nat.Prime 180143985094819841 := by
  apply prime_of_cert 180143985094819841 6 (List.replicate 55 2 ++ [5]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 5] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_205220027820018761729 : Nat.Prime 205220027820018761729 := by
  apply prime_of_cert 205220027820018761729 3 (List.replicate 61 2 ++ [89]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 89] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_41173132772519719206913 : Nat.Prime 41173132772519719206913 := by
  apply prime_of_cert 41173132772519719206913 5 (List.replicate 67 2 ++ [3, 3] ++ [31]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 31] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_9143578793 : Nat.Prime 9143578793 := by
  apply prime_of_cert 9143578793 5 ([2, 2, 2] ++ [17] ++ [23, 23] ++ [73] ++ [1741]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 17, 23, 73, 1741] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_13576803638250229989377 : Nat.Prime 13576803638250229989377 := by
  apply prime_of_cert 13576803638250229989377 3 (List.replicate 69 2 ++ [23]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 23] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_4901816409218691731816449 : Nat.Prime 4901816409218691731816449 := by
  apply prime_of_cert 4901816409218691731816449 7 (List.replicate 73 2 ++ [3] ++ [173]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 173] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_19391 : Nat.Prime 19391 := by
  apply prime_of_cert 19391 11 ([2] ++ [5] ++ [7] ++ [277]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 5, 7, 277] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_183142816938650580677558273 : Nat.Prime 183142816938650580677558273 := by
  apply prime_of_cert 183142816938650580677558273 3 (List.replicate 73 2 ++ [19391]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 19391] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl <;> first
    | exact prime_19391
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_1488074347150019642578173953 : Nat.Prime 1488074347150019642578173953 := by
  apply prime_of_cert 1488074347150019642578173953 3 (List.replicate 75 2 ++ [7] ++ [17] ++ [331]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 7, 17, 331] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_107367629 : Nat.Prime 107367629 := by
  apply prime_of_cert 107367629 3 ([2, 2] ++ [29] ++ [113] ++ [8191]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 29, 113, 8191] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_15358129 : Nat.Prime 15358129 := by
  apply prime_of_cert 15358129 7 (List.replicate 4 2 ++ [3] ++ [53] ++ [6037]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 53, 6037] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_41201 : Nat.Prime 41201 := by
  apply prime_of_cert 41201 3 (List.replicate 4 2 ++ [5, 5] ++ [103]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 5, 103] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_58309 : Nat.Prime 58309 := by
  apply prime_of_cert 58309 6 ([2, 2] ++ [3] ++ [43] ++ [113]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 3, 43, 113] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_128657 : Nat.Prime 128657 := by
  apply prime_of_cert 128657 6 (List.replicate 4 2 ++ [11] ++ [17] ++ [43]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 11, 17, 43] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 15000 in
private theorem prime_269665073 : Nat.Prime 269665073 := by
  apply prime_of_cert 269665073 3 (List.replicate 4 2 ++ [131] ++ [128657]) (by decide +kernel)
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  have options : q ∈ ([2, 131, 128657] : List ℕ) := by
    simp_all [or_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at options
  rcases options with rfl | rfl | rfl <;> first
    | exact prime_128657
    | norm_num


private theorem binary_exclusions {P : Finset ℕ} {a : ℕ} (ha : a % 4 = 2)
    (h103 : 103 ∈ P)
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → q ∣ 2 ^ a + 1 → q ∈ P)
    (child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (lock : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → q ∣ 2 ^ a + 1 → ∀ p ∈ P, ¬ q ∣ p + 1)
    (five : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (three : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    ∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ a := by
  intro l hl h2 hle hd
  have hu : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have heq : 2 * (a / 2) = a := by omega
  have hlu : l ∣ a / 2 := ((hl.dvd_mul.mp (heq.symm ▸ hd : l ∣ 2 * (a / 2)))).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h))
  obtain ⟨w, hw⟩ := hlu
  have hwodd := (Nat.odd_mul.mp (hw ▸ hu : Odd (l * w))).2
  have lift : 2 ^ (2 * l) + 1 ∣ 2 ^ a + 1 := by
    have e : (2 * l) * w = a := by rw [Nat.mul_assoc, ← hw, heq]
    simpa only [one_pow, ← pow_mul, e] using hwodd.nat_add_dvd_pow_add_pow (2 ^ (2 * l)) 1
  have start (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h23 : q ≠ 23)
      (hdiv : q ∣ 2 ^ (2*l) + 1) : q ∈ P := seed q hq h2 h23 (hdiv.trans lift)
  have cases : l ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] : List ℕ) := by
    have census : ∀ i : Fin 132, i.val.Prime → i.val ≠ 2 → i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] : List ℕ) := by decide +kernel
    exact census ⟨l, by omega⟩ hl h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lock 13 (by decide) (by decide) (by decide) ((by decide : 13 ∣ 2 ^ (2 * 3) + 1).trans lift) 103 h103 (by decide)
  · have h0 := start 41 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 41 ≠ 5) (three 41 h0 (by decide +kernel))
  · have h0 := start 29 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 29 h0 (by decide +kernel)
  · have h0 := start 397 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have h1 := child 199 (by norm_num) (by decide) (by decide) 397 h0 (by decide +kernel)
    exact five 199 h1 (by decide +kernel)
  · have h0 := start 53 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 53 ≠ 5) (three 53 h0 (by decide +kernel))
  · have h0 := start 137 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 137 ≠ 5) (three 137 h0 (by decide +kernel))
  · have h0 := start 229 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 229 h0 (by decide +kernel)
  · have h0 := start 1013 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 1013 ≠ 5) (three 1013 h0 (by decide +kernel))
  · have h0 := start 107367629 prime_107367629 (by decide) (by decide) (by decide +kernel)
    exact five 107367629 h0 (by decide +kernel)
  · have h0 := start 8681 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 8681 ≠ 5) (three 8681 h0 (by decide +kernel))
  · have h0 := start 149 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 149 h0 (by decide +kernel)
  · have h0 := start 10169 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 10169 h0 (by decide +kernel)
  · have h0 := start 173 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 173 ≠ 5) (three 173 h0 (by decide +kernel))
  · have h0 := start 3761 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 3761 ≠ 5) (three 3761 h0 (by decide +kernel))
  · have h0 := start 15358129 prime_15358129 (by decide) (by decide) (by decide +kernel)
    exact five 15358129 h0 (by decide +kernel)
  · have h0 := start 1181 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 1181 ≠ 5) (three 1181 h0 (by decide +kernel))
  · have h0 := start 1709 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 1709 h0 (by decide +kernel)
  · have h0 := start 269 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 269 h0 (by decide +kernel)
  · have h0 := start 569 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 569 h0 (by decide +kernel)
  · have h0 := start 293 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 293 ≠ 5) (three 293 h0 (by decide +kernel))
  · have h0 := start 317 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 317 ≠ 5) (three 317 h0 (by decide +kernel))
  · have h0 := start 997 (by norm_num) (by decide) (by decide) (by decide +kernel)
    have h1 := child 499 (by norm_num) (by decide) (by decide) 997 h0 (by decide +kernel)
    exact five 499 h1 (by decide +kernel)
  · have h0 := start 1069 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 1069 h0 (by decide +kernel)
  · have h0 := start 389 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 389 h0 (by decide +kernel)
  · have h0 := start 809 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 809 h0 (by decide +kernel)
  · have h0 := start 41201 prime_41201 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 41201 ≠ 5) (three 41201 h0 (by decide +kernel))
  · have h0 := start 857 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact (by decide : 857 ≠ 5) (three 857 h0 (by decide +kernel))
  · have h0 := start 5669 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 5669 h0 (by decide +kernel)
  · have h0 := start 58309 prime_58309 (by decide) (by decide) (by decide +kernel)
    exact five 58309 h0 (by decide +kernel)
  · have h0 := start 509 (by norm_num) (by decide) (by decide) (by decide +kernel)
    exact five 509 h0 (by decide +kernel)
  · have h0 := start 269665073 prime_269665073 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 269665073 ≠ 5) (three 269665073 h0 (by decide +kernel))


private theorem forbidden_level {P : Finset ℕ} {t : ℕ}
    (seed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → q ∣ 1 + 23 ^ (2 ^ t) → q ∈ P)
    (child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 23 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (five : ∀ p ∈ P, ¬ 5 ∣ p + 1)
    (three : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    t ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ) := by
  have start (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h23 : q ≠ 23)
      (hrem : (1 % q + ((fun x : ℕ => (x * x) % q)^[t]) (23 % q)) % q = 0) : q ∈ P :=
    seed q hq h2 h23 (Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, square_residue23]; exact hrem))
  intro ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := start 3029763883009 prime_3029763883009 (by decide) (by decide) (by decide +kernel)
    exact five 3029763883009 h0 (by decide +kernel)
  · have h0 := start 3221225473 prime_3221225473 (by decide) (by decide) (by decide +kernel)
    have h1 := child 79 (by norm_num) (by decide) (by decide) 3221225473 h0 (by decide +kernel)
    exact five 79 h1 (by decide +kernel)
  · have h0 := start 19378892439553 prime_19378892439553 (by decide) (by decide) (by decide +kernel)
    have h1 := child 2297 (by norm_num) (by decide) (by decide) 19378892439553 h0 (by decide +kernel)
    exact (by decide : 2297 ≠ 5) (three 2297 h1 (by decide +kernel))
  · have h0 := start 39582418599937 prime_39582418599937 (by decide) (by decide) (by decide +kernel)
    have h1 := child 121418461963 prime_121418461963 (by decide) (by decide) 39582418599937 h0 (by decide +kernel)
    have h2 := child 29 (by norm_num) (by decide) (by decide) 121418461963 h1 (by decide +kernel)
    exact five 29 h2 (by decide +kernel)
  · have h0 := start 6597069766657 prime_6597069766657 (by decide) (by decide) (by decide +kernel)
    have h1 := child 46004029 prime_46004029 (by decide) (by decide) 6597069766657 h0 (by decide +kernel)
    exact five 46004029 h1 (by decide +kernel)
  · have h0 := start 180143985094819841 prime_180143985094819841 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 180143985094819841 ≠ 5) (three 180143985094819841 h0 (by decide +kernel))
  · have h0 := start 205220027820018761729 prime_205220027820018761729 (by decide) (by decide) (by decide +kernel)
    exact five 205220027820018761729 h0 (by decide +kernel)
  · have h0 := start 41173132772519719206913 prime_41173132772519719206913 (by decide) (by decide) (by decide +kernel)
    have h1 := child 9143578793 prime_9143578793 (by decide) (by decide) 41173132772519719206913 h0 (by decide +kernel)
    exact (by decide : 9143578793 ≠ 5) (three 9143578793 h1 (by decide +kernel))
  · have h0 := start 13576803638250229989377 prime_13576803638250229989377 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 13576803638250229989377 ≠ 5) (three 13576803638250229989377 h0 (by decide +kernel))
  · have h0 := start 4901816409218691731816449 prime_4901816409218691731816449 (by decide) (by decide) (by decide +kernel)
    exact five 4901816409218691731816449 h0 (by decide +kernel)
  · have h0 := start 183142816938650580677558273 prime_183142816938650580677558273 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 183142816938650580677558273 ≠ 5) (three 183142816938650580677558273 h0 (by decide +kernel))
  · have h0 := start 1488074347150019642578173953 prime_1488074347150019642578173953 (by decide) (by decide) (by decide +kernel)
    exact (by decide : 1488074347150019642578173953 ≠ 5) (three 1488074347150019642578173953 h0 (by decide +kernel))

private theorem layer_of_candidate {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (ha : padicValNat 2 n % 4 = 2) (h103 : 103 ∣ n) :
    (n.factorization 23).factorization 2 ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ) ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ padicValNat 2 n) := by
  obtain ⟨h23, hsimple⟩ := OMA.ZW8S.simple_of_unique_repeated hn.2.ne' hs
  have hp23 : Nat.Prime 23 := by norm_num
  have he : n.factorization 23 ≠ 0 := (hp23.factorization_pos_of_dvd hn.2.ne' h23).ne'
  have hp := Nat.mem_primeFactors.mpr ⟨hp23, h23, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hp (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child, twoSeed, unique, lock, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) hp23) E
  have notZ {q : ℕ} (h : q ≠ 23) : q ∉ ({23} : Finset ℕ) := by simpa using h
  have hf := five_dvd_two_pow_add_one ha
  have hfP := twoSeed 5 (by decide) (by decide) (notZ (by decide)) hf
  let e := n.factorization 23
  let t := e.factorization 2
  let w := e / 2 ^ t
  have eqn : 2 ^ t * w = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hw : Odd w := by
    have h : ¬2 ∣ w := Nat.not_dvd_ordCompl Nat.prime_two he
    exact Nat.not_even_iff_odd.mp (fun h' => h (even_iff_two_dvd.mp h'))
  have lift : 1 + 23 ^ (2 ^ t) ∣ 1 + 23 ^ e := by
    have hd := hw.nat_add_dvd_pow_add_pow (23 ^ (2 ^ t)) 1
    simpa only [one_pow, ← pow_mul, eqn, Nat.add_comm _ 1] using hd
  have h103P : 103 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨by norm_num, h103, hn.2.ne'⟩⟩, by decide⟩
  refine ⟨?_, binary_exclusions ha h103P
    (fun q hq h2 hz => twoSeed q hq h2 (notZ hz))
    (fun q hq h2 hz => child q hq h2 (notZ hz))
    (fun q hq h2 hz => lock q hq h2 (notZ hz))
    (lock 5 (by decide) (by decide) (notZ (by decide)) hf)
    (fun p hpm h3 => unique 3 (by decide) (by decide) (notZ (by decide)) p hpm 5 hfP h3 (by decide))⟩
  apply forbidden_level (P := _) (t := t)
  · exact fun q hq h2 hz hd => seed q hq h2 (notZ hz) (hd.trans lift)
  · exact fun q hq h2 hz => child q hq h2 (notZ hz)
  · exact lock 5 (by decide) (by decide) (notZ (by decide)) hf
  · exact fun p hpm h3 => unique 3 (by decide) (by decide) (notZ (by decide)) p hpm 5 hfP h3 (by decide)

def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → t ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ padicValNat 2 n) →
    (n.factorization 23).factorization 2 = t → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ p ∈ ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ), p ∣ n) →
    (∀ l : ℕ, l.Prime → l ≠ 2 → l ≤ 131 → ¬ l ∣ padicValNat 2 n) →
    2 ^ k ∣ n.factorization 23 → padicValNat 2 n ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro hlocal ⟨k, htail⟩
  let admissible (t : ℕ) := 3 ≤ t ∧ t ∉ ([25, 29, 31, 38, 40, 50, 59, 66, 67, 70, 71, 74] : List ℕ)
  let bound (t : ℕ) := if h : admissible t then (hlocal t h.1 h.2).choose else 0
  refine ⟨max k ((Finset.range k).sup bound), ?_⟩
  intro n hn z hz hs he ha h20 h28 _ _ _ _ _ hcore
  have hze := Finset.mem_singleton.mp hz
  subst z
  have hh := h28 (by decide)
  let t := (n.factorization 23).factorization 2
  have ep : n.factorization 23 ≠ 0 := by
    have hd := (hs 23).mpr rfl
    exact ((by norm_num : Nat.Prime 23).factorization_pos_of_dvd hn.2.ne'
      ((dvd_pow_self 23 two_ne_zero).trans hd.2.2)).ne'
  have hpow : 2 ^ t ∣ n.factorization 23 := Nat.ordProj_dvd _ _
  have aux := layer_of_candidate hn hs ha (hcore 103 (by decide))
  by_cases hk : k ≤ t
  · exact le_trans (htail n hn hs ha h20 hh hcore aux.2 ((pow_dvd_pow 2 hk).trans hpow)) (le_max_left _ _)
  · have h8 : 2 ^ 3 ∣ n.factorization 23 := Nat.dvd_of_mod_eq_zero he
    have ht3 : 3 ≤ t := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ep).mp h8
    have ok : admissible t := ⟨ht3, aux.1⟩
    have here : padicValNat 2 n ≤ bound t := by
      simp only [bound, dif_pos ok]
      exact (hlocal t ok.1 ok.2).choose_spec n hn hs ha h20 hh hcore aux.2 rfl
    exact here.trans ((Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega : t < k))).trans
      (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R2
