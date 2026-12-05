import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1
-- Credit: @Carson1903

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
  (odd_multiple_factor component_divisor)

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel ((b ^ 16) % m) (e / 16) ((acc * b ^ (e % 16)) % m)

private lemma powModAux_eq (m fuel b e acc : ℕ) (hfuel : e < 16 ^ fuel) (hacc : acc < m) :
    powModAux m fuel b e acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using hfuel
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ k ih =>
    unfold powModAux
    by_cases he : e = 0
    · simp [he, Nat.mod_eq_of_lt hacc]
    · simp only [he, ↓reduceIte]
      have hm_pos : 0 < m := by omega
      have hdiv : e / 16 < 16 ^ k := by
        rw [pow_succ'] at hfuel
        omega
      have hpow16 : ((b ^ 16) % m) ^ (e / 16) % m = (b ^ (16 * (e / 16))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
      rw [ih _ _ _ hdiv (Nat.mod_lt _ hm_pos)]
      have heq : e = 16 * (e / 16) + e % 16 := (Nat.div_add_mod e 16).symm
      calc (((acc * b ^ (e % 16)) % m) * ((b ^ 16) % m) ^ (e / 16)) % m
          = (((acc * b ^ (e % 16)) % m) % m * (((b ^ 16) % m) ^ (e / 16) % m)) % m := Nat.mul_mod _ _ _
        _ = ((acc * b ^ (e % 16)) % m * (b ^ (16 * (e / 16)) % m)) % m := by rw [Nat.mod_mod, hpow16]
        _ = (acc * b ^ (e % 16) * b ^ (16 * (e / 16))) % m := (Nat.mul_mod _ _ _).symm
        _ = (acc * b ^ e) % m := by
            congr 1
            conv_rhs => rw [heq, pow_add]
            ring

private lemma dvd_mem_of_list_prod_pow {hs : List (ℕ × ℕ)} (hpr : ∀ x ∈ hs, x.1.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ (hs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ hs, q = x.1 := by
  induction hs with
  | nil =>
    simp at hd
    exact absurd hd hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqx | hqxs
    · have hqd : q ∣ x.1 := hq.dvd_of_dvd_pow hqx
      have hx : x.1.Prime := hpr x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqd⟩
    · obtain ⟨y, hy, rfl⟩ := ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs
      exact ⟨y, List.mem_cons_of_mem x hy, rfl⟩

private lemma prime_of_lucas {p g fuel : ℕ} (hp2 : 2 ≤ p) (hs : List (ℕ × ℕ))
    (hprod : p - 1 = (hs.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ hs, x.1.Prime)
    (hfuel : p - 1 < 16 ^ fuel)
    (hfull : powModAux p fuel g (p - 1) 1 = 1)
    (hsub : ∀ x ∈ hs, powModAux p fuel g ((p - 1) / x.1) 1 ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1lt : 1 < p := by omega
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · have hpm : g ^ (p - 1) % p = 1 := by
      have h := powModAux_eq p fuel g (p - 1) 1 hfuel h1lt
      rw [one_mul, hfull] at h
      exact h.symm
    have hc : ((g ^ (p - 1) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := congrArg Nat.cast hpm
    rw [ZMod.natCast_mod] at hc
    simpa using hc
  · intro q hq hqd
    rw [hprod] at hqd
    obtain ⟨x, hxmem, rfl⟩ := dvd_mem_of_list_prod_pow hpr hq hqd
    intro heq
    apply hsub x hxmem
    have hdiv_lt : (p - 1) / x.1 < 16 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [powModAux_eq p fuel g ((p - 1) / x.1) 1 hdiv_lt h1lt, one_mul]
    have hc : ((g ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using heq
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    rwa [Nat.mod_eq_of_lt h1lt] at hm

private lemma prime_100297 : Nat.Prime 100297 := by
  refine prime_of_lucas (g := 13) (fuel := 6) (by decide) [(2, 3), (3, 2), (7, 1), (199, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_876769 : Nat.Prime 876769 := by
  refine prime_of_lucas (g := 7) (fuel := 7) (by decide) [(2, 5), (3, 1), (9133, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide

private lemma prime_1604753 : Nat.Prime 1604753 := by
  refine prime_of_lucas (g := 3) (fuel := 7) (by decide) [(2, 4), (100297, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_100297
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide

private lemma prime_10608557 : Nat.Prime 10608557 := by
  refine prime_of_lucas (g := 2) (fuel := 8) (by decide) [(2, 2), (7, 1), (223, 1), (1699, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_10948139 : Nat.Prime 10948139 := by
  refine prime_of_lucas (g := 2) (fuel := 8) (by decide) [(2, 1), (23, 1), (29, 2), (283, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_41723579 : Nat.Prime 41723579 := by
  refine prime_of_lucas (g := 2) (fuel := 8) (by decide) [(2, 1), (13, 1), (1604753, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1604753
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide

private lemma prime_83447159 : Nat.Prime 83447159 := by
  refine prime_of_lucas (g := 11) (fuel := 9) (by decide) [(2, 1), (41723579, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_41723579
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide
    · decide

private lemma prime_6130957841 : Nat.Prime 6130957841 := by
  refine prime_of_lucas (g := 3) (fuel := 10) (by decide) [(2, 4), (5, 1), (7, 1), (10948139, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10948139
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_131032285291 : Nat.Prime 131032285291 := by
  refine prime_of_lucas (g := 2) (fuel := 11) (by decide) [(2, 1), (3, 2), (5, 1), (32363, 1), (44987, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide

private lemma prime_220714482277 : Nat.Prime 220714482277 := by
  refine prime_of_lucas (g := 5) (fuel := 11) (by decide) [(2, 2), (3, 2), (6130957841, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6130957841
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide

private lemma prime_6813678835133 : Nat.Prime 6813678835133 := by
  refine prime_of_lucas (g := 2) (fuel := 13) (by decide) [(2, 2), (13, 1), (131032285291, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_131032285291
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide

private lemma prime_25353082741699 : Nat.Prime 25353082741699 := by
  refine prime_of_lucas (g := 2) (fuel := 13) (by decide) [(2, 1), (3, 2), (16879, 1), (83447159, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_83447159
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_31618624099079 : Nat.Prime 31618624099079 := by
  refine prime_of_lucas (g := 17) (fuel := 13) (by decide) [(2, 1), (1789, 1), (10079, 1), (876769, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_876769
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide

private lemma prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  refine prime_of_lucas (g := 5) (fuel := 15) (by decide) [(2, 1), (20939, 1), (220714482277, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_220714482277
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide
    · decide
    · decide

private lemma prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  refine prime_of_lucas (g := 11) (fuel := 37) (by decide) [(2, 4), (3, 1), (8861, 1), (10608557, 1), (25353082741699, 1), (9243081088796207, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

private lemma prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  refine prime_of_lucas (g := 43) (fuel := 53) (by decide) [(2, 11), (3, 1), (5, 1), (7, 1), (13, 1), (31618624099079, 1), (1057372046781162536274034354686893329625329, 1)] (by decide) ?_ (by decide) (by decide) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

private lemma solve_f8 {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h5 : 5 ∣ n)
    (h48 : 48 ≤ padicValNat 2 n)
    (ha : padicValNat 2 n % 512 = 256)
    (hSw : S = {1238926361552897, w}) (hwhi : w ≤ 25000) : False := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  let P : ℕ := 93461639715357977769163558199606896584051237541638188580280321
  let R : ℕ := 6813678835133
  have hPprime : P.Prime := prime_93461639715357977769163558199606896584051237541638188580280321
  have hRprime : R.Prime := prime_6813678835133
  have hP_f8 : P ∣ 2 ^ 256 + 1 := by
    refine ⟨1238926361552897, ?_⟩
    have h256 : (2 : ℕ) ^ 256 = ((2 : ℕ) ^ 128) ^ 2 := by rw [← pow_mul]
    rw [h256]
    decide
  have hP_a : P ∣ 2 ^ padicValNat 2 n + 1 :=
    hP_f8.trans (odd_multiple_factor (b := 2) (d := 256) (m := padicValNat 2 n) (by simpa using ha))
  clear hP_f8
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hPcop : P.Coprime 2 :=
    hPprime.coprime_iff_not_dvd.mpr fun hd =>
      (by decide : P ≠ 2) ((Nat.prime_dvd_prime_iff_eq hPprime Nat.prime_two).mp hd)
  have hPn : P ∣ n := component_divisor hn Nat.prime_two h2n hPcop (by rwa [h2fac])
  have hPnotS : P ∉ S := by
    intro hPS
    rw [hSw] at hPS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hPS
    rcases hPS with h1 | h2
    · exact (by decide : P ≠ 1238926361552897) h1
    · have hgt : 25000 < P := by decide
      omega
  have hPfac : n.factorization P = 1 := by
    have h1 : 1 ≤ n.factorization P := hPprime.factorization_pos_of_dvd hpos.ne' hPn
    have hlt2 : n.factorization P < 2 := by
      by_contra hge2
      have hsq : P ^ 2 ∣ n := (Nat.pow_dvd_pow P (by omega)).trans (Nat.ordProj_dvd n P)
      exact hPnotS ((hS P).mpr ⟨hPprime, by decide, hsq⟩)
    omega
  have hR_dvd_P1 : R ∣ P ^ n.factorization P + 1 := by
    rw [hPfac, pow_one]
    exact ⟨13716766225236039887578171255933432883472866382634, by decide⟩
  have hRcop : R.Coprime 2 :=
    hRprime.coprime_iff_not_dvd.mpr fun hd =>
      (by decide : R ≠ 2) ((Nat.prime_dvd_prime_iff_eq hRprime Nat.prime_two).mp hd)
  have hRn : R ∣ n := component_divisor hn hPprime hPn hRcop hR_dvd_P1
  have hRnotS : R ∉ S := by
    intro hRS
    rw [hSw] at hRS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRS
    rcases hRS with h1 | h2
    · exact (by decide : R ≠ 1238926361552897) h1
    · have hgt : 25000 < R := by decide
      omega
  have hRfac : n.factorization R = 1 := by
    have h1 : 1 ≤ n.factorization R := hRprime.factorization_pos_of_dvd hpos.ne' hRn
    have hlt2 : n.factorization R < 2 := by
      by_contra hge2
      have hsq : R ^ 2 ∣ n := (Nat.pow_dvd_pow R (by omega)).trans (Nat.ordProj_dvd n R)
      exact hRnotS ((hS R).mpr ⟨hRprime, by decide, hsq⟩)
    omega
  have h5prime : Nat.Prime 5 := by decide
  have h5notS : 5 ∉ S := fun h5S => by have := (hmin 5 h5S).1; omega
  have h5fac : n.factorization 5 = 1 := by
    have h1 : 1 ≤ n.factorization 5 := h5prime.factorization_pos_of_dvd hpos.ne' h5
    have hlt2 : n.factorization 5 < 2 := by
      by_contra hge2
      have hsq : 5 ^ 2 ∣ n := (Nat.pow_dvd_pow 5 (by omega)).trans (Nat.ordProj_dvd n 5)
      exact h5notS ((hS 5).mpr ⟨h5prime, by decide, hsq⟩)
    omega
  have hRne5 : R ≠ 5 := by decide
  have hsub : ({R, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hRprime, hRn, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨h5prime, h5, hpos.ne'⟩
  have hprod_dvd : (1 + R ^ n.factorization R) * (1 + 5 ^ n.factorization 5) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({R, 5} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hRne5, hs] at h1
    exact h1
  have h3R : 3 ∣ 1 + R ^ n.factorization R := by
    rw [hRfac, pow_one]
    decide
  have h35 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
    rw [h5fac, pow_one]
    decide
  have h9_2n : 3 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul h3R h35).trans hprod_dvd
  have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left h9_2n
  have h3S : 3 ∈ S := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := (hmin 3 h3S).1
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hmin _ _ h5 _ _ _ _ _ _ _ h48 ha _ w hSw _ hwhi _ _ _
  exact False.elim (solve_f8 hn hS hmin h5 h48 ha hSw hwhi)
