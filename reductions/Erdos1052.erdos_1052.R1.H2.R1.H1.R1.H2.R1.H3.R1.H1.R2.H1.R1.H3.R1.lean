import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
import Mathlib

/-!
In the branch where 313 supplies 157, six extra primes are forced by
separate rational path-weight bounds. The absence of any one lowers the
upper bound for abundance below two. Closure under successors forces 199
from 397. The path argument follows @AllInStride's depth-three estimate,
@DPS0340's forest and telescoping bounds, and @hkvst's leaf rectangle.
@BulletproofXXII independently identified 397 and 997 as target exclusions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen tail_bound one_add_le_B facts one_add_pow_dvd_of_odd_mul two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
theorem smooth64 : ∀ k : Fin 64, k.val % 2 = 0 →
    (∀ f ∈ ([3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ¬ f ∣ k.val) →
    k.val ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ) := by decide

/-- A successor below 64 c of a prime c > 31 is c * k - 1 with k even and 5-smooth. -/
theorem kform {c p : ℕ} (hc : 31 < c) (hodd : c % 2 = 1) (hp : p.Prime) (hd : c ∣ p + 1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → c ≤ f)
    (hlt : p + 1 < c * 64) :
    ∃ k ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ), p + 1 = c * k := by
  obtain ⟨k, hk⟩ := hd
  have hk64 : k < 64 := by
    by_contra h
    push Not at h
    have hmul : c * 64 ≤ c * k := Nat.mul_le_mul_left c h
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hc3 : c ∣ 3 := ⟨k, hk⟩
    have hle := Nat.le_of_dvd (by norm_num) hc3
    omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hkeven : k % 2 = 0 := by
    have h1 : (c * k) % 2 = 0 := by omega
    rw [Nat.mul_mod, hodd] at h1
    omega
  have hsm := smooth64 ⟨k, hk64⟩ hkeven (by
    intro f hf hfk
    have hfp : f.Prime ∧ f ≠ 2 ∧ f ≠ 5 ∧ f ≤ 31 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hdiv : f ∣ p + 1 := by rw [hk]; exact Dvd.dvd.mul_left hfk c
    have hle := least f hfp.1 hfp.2.1 (by simp [hfp.2.2.1]) hdiv
    omega)
  exact ⟨k, hsm, hk⟩

private def leafSet : Finset ℕ := {19, 79, 199, 499, 1249, 1279, 1999, 4999, 5119, 12799,
  20479, 31249, 49999, 51199, 79999, 81919, 199999, 799999}

private def tailFactor : ℚ :=
  (81920/81918)*(409600/409598)*(2048000/2047998)*(10240000/10239998)*
    (51200000/51199998)*(256000000/255999998)*(78125/78122)

/-- The prime leaves 2^k 5^j - 1 in the rectangle k ≤ 14, j ≤ 6 lie in leafSet; the complement is
telescoped row by row (after @hkvst). -/
private def rectDivisor : ℕ → ℕ → ℕ
  | 1, 1 => 3
  | 1, 2 => 7
  | 1, 3 => 3
  | 1, 5 => 3
  | 2, 2 => 3
  | 2, 4 => 3
  | 2, 5 => 29
  | 2, 6 => 3
  | 3, 1 => 3
  | 3, 3 => 3
  | 3, 5 => 3
  | 3, 6 => 7
  | 4, 2 => 3
  | 4, 4 => 3
  | 4, 6 => 3
  | 5, 1 => 3
  | 5, 2 => 17
  | 5, 3 => 3
  | 5, 4 => 7
  | 5, 5 => 3
  | 5, 6 => 31
  | 6, 1 => 11
  | 6, 2 => 3
  | 6, 3 => 19
  | 6, 4 => 3
  | 6, 6 => 3
  | 7, 1 => 3
  | 7, 2 => 7
  | 7, 3 => 3
  | 7, 5 => 3
  | 7, 6 => 17
  | 8, 2 => 3
  | 8, 3 => 11
  | 8, 4 => 3
  | 8, 6 => 3
  | 9, 1 => 3
  | 9, 3 => 3
  | 9, 4 => 23
  | 9, 5 => 3
  | 9, 6 => 7
  | 10, 2 => 3
  | 10, 3 => 31
  | 10, 4 => 3
  | 10, 5 => 11
  | 10, 6 => 3
  | 11, 1 => 3
  | 11, 3 => 3
  | 11, 4 => 7
  | 11, 5 => 3
  | 11, 6 => 263
  | 12, 2 => 3
  | 12, 3 => 79
  | 12, 4 => 3
  | 12, 5 => 2411
  | 12, 6 => 3
  | 13, 1 => 3
  | 13, 2 => 7
  | 13, 3 => 3
  | 13, 4 => 719
  | 13, 5 => 3
  | 13, 6 => 7937
  | 14, 2 => 3
  | 14, 3 => 839
  | 14, 4 => 3
  | 14, 5 => 3251
  | 14, 6 => 3
  | _, _ => 0

private theorem five_leaves {S : Finset ℕ} {β : ℕ → ℚ} (omitted : ℕ) (no : omitted ∉ S)
    (pr : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*5^j)
    (hW : ∀ q ∈ leafSet, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ leafSet.erase omitted, β q) * tailFactor := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let k := fun q : ℕ => padicValNat 2 (q+1)
  let j := fun q : ℕ => padicValNat 5 (q+1)
  have coord (q : ℕ) (hq : q ∈ S) : 1 ≤ k q ∧ 1 ≤ j q ∧ q+1 = 2^(k q)*5^(j q) := by
    obtain ⟨a,b,ha,hb,e⟩ := form q hq
    have hk : k q = a := by
      dsimp only [k]
      rw [e, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_two.dvd_of_dvd_pow hd
          norm_num at this), add_zero]
    have hj : j q = b := by
      dsimp only [j]
      rw [e, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.prime_five.dvd_of_dvd_pow hd
          norm_num at this), zero_add, padicValNat.prime_pow]
    exact ⟨hk ▸ ha, hj ▸ hb, by rwa [hk,hj]⟩
  let T := S.filter (fun q => j q ≤ 6)
  let A := T.filter (fun q => k q ≤ 14)
  let B := T.filter (fun q => ¬ k q ≤ 14)
  let C := S.filter (fun q => ¬ j q ≤ 6)
  have inT {q} (h : q ∈ T) : q ∈ S := (Finset.mem_filter.mp h).1
  have inA {q} (h : q ∈ A) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inB {q} (h : q ∈ B) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inC {q} (h : q ∈ C) : q ∈ S := (Finset.mem_filter.mp h).1
  have cells : ∀ a : Fin 15, ∀ b : Fin 7, 1 ≤ a.val → 1 ≤ b.val →
      let t := 2^a.val*5^b.val-1
      let d := rectDivisor a.val b.val; t ∈ leafSet ∨ 1 < d ∧ d < t ∧ d ∣ t := by decide +kernel
  have sub : A ⊆ leafSet := by
    intro q hq
    obtain ⟨x,lo⟩ := Finset.mem_filter.mp hq
    have hi : j q ≤ 6 := (Finset.mem_filter.mp x).2
    obtain ⟨hk,hj,eq⟩ := coord q (inA hq)
    have arg := cells ⟨k q,by omega⟩ ⟨j q,by omega⟩ hk hj
    dsimp only at arg
    rw [← eq,Nat.add_sub_cancel] at arg
    rcases arg with member | ⟨hd, hlt, hdvd⟩
    · exact member
    · rcases (pr q (inA hq)).eq_one_or_self_of_dvd _ hdvd with one | same <;> omega
  have boundA : ∏ q ∈ A, β q ≤ ∏ q ∈ leafSet.erase omitted, β q :=
    prod_subset_one_le
      (fun q hq => Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ inA hq),sub hq⟩)
      (fun q hq => (hβ q (inA hq)).1) (fun q hq => hW q (Finset.mem_of_mem_erase hq))
  let J : Finset ℕ := {1,2,3,4,5,6}
  let bound (d : ℕ) : ℚ := (2^14*5^d)/(2^14*5^d-2)
  have inJ : ∀ q ∈ B, j q ∈ J := by
    intro q hq
    have lo := (coord q (inB hq)).2.1
    have hi : j q ≤ 6 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    simp only [J,Finset.mem_insert,Finset.mem_singleton]
    omega
  have band (d : ℕ) (hd : d ∈ J) : ∏ q ∈ B.filter (fun q => j q = d), β q ≤ bound d := by
    have hd1 : 1 ≤ d := by
      simp only [J,Finset.mem_insert,Finset.mem_singleton] at hd
      omega
    apply leaf5_fixed_j_bound (k0:=15) (j:=d) (by decide) hd1
    · intro q hq; exact hβ q (inB (Finset.mem_filter.mp hq).1)
    · intro q hq
      obtain ⟨qb,eq⟩ := Finset.mem_filter.mp hq
      have large : ¬ k q ≤ 14 := (Finset.mem_filter.mp qb).2
      exact ⟨k q,by omega,by simpa [eq] using (coord q (inB qb)).2.2⟩
  have boundB : ∏ q ∈ B, β q ≤ (81920/81918)*(409600/409598)*(2048000/2047998)*(10240000/10239998)*
      (51200000/51199998)*(256000000/255999998) := by
    rw [← Finset.prod_fiberwise_of_maps_to inJ β]
    calc
      _ ≤ ∏ d ∈ J, bound d := Finset.prod_le_prod
        (fun d _ => Finset.prod_nonneg fun q hq => (hβ q (inB (Finset.mem_filter.mp hq).1)).1) band
      _ = _ := by norm_num [J,bound,Finset.prod_insert]
  have boundC : ∏ q ∈ C, β q ≤ 78125/78122 := by
    have h := leaf5_box_bound (j0:=7) (by decide) C β
      (fun q hq => hβ q (inC hq)) (fun q hq => by
        obtain ⟨hk,_,eq⟩ := coord q (inC hq)
        have high : ¬ j q ≤ 6 := (Finset.mem_filter.mp hq).2
        exact ⟨k q,j q,hk,by omega,eq⟩)
    convert h using 1 <;> norm_num
  have hB0 := Finset.prod_nonneg (fun q (hq : q ∈ B) => (hβ q (inB hq)).1)
  have hC0 := Finset.prod_nonneg (fun q (hq : q ∈ C) => (hβ q (inC hq)).1)
  have hW0 : (0:ℚ) ≤ ∏ q ∈ leafSet.erase omitted, β q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q (Finset.mem_of_mem_erase hq)))
  have hAB := mul_le_mul boundA boundB hB0 hW0
  have hABC := mul_le_mul hAB boundC hC0 (mul_nonneg hW0 (by norm_num))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => j q ≤ 6) β,
      ← Finset.prod_filter_mul_prod_filter_not T (fun q => k q ≤ 14) β]
  exact hABC.trans_eq (by dsimp [tailFactor]; ring)


private theorem mersenne_values {q k : ℕ} (hq : q.Prime) (pow : q+1=2^k) (size : q<131071) :
    q=3 ∨ q=7 ∨ q=31 ∨ q=127 ∨ q=8191 := by
  have depth : k<17 := by
    by_contra! bad
    have lower := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
    norm_num at lower
    omega
  have limited : ∀ i : Fin 17, let r := 2^i.val-1;
      r=3 ∨ r=7 ∨ r=31 ∨ r=127 ∨ r=8191 ∨
        r < 2 ∨ ∃ d : Fin 40, 1<d.val ∧ d.val<r ∧ d.val∣r := by
    decide +kernel
  have eq : q=2^k-1 := by omega
  rcases limited ⟨k,depth⟩ with a | b | c | d | e | small | ⟨w,lo,hi,div⟩
  · exact Or.inl (eq.trans a)
  · exact Or.inr (Or.inl (eq.trans b))
  · exact Or.inr (Or.inr (Or.inl (eq.trans c)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq.trans d))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq.trans e))))
  · exact False.elim ((Nat.not_lt.mpr hq.two_le) (eq.symm ▸ small))
  · change w.val < 2^k-1 at hi
    have hdiv : w.val ∣ q := eq.symm ▸ div
    rcases (Nat.dvd_prime hq).mp hdiv with one | whole
    · omega
    · omega

private theorem mersenne_bound_extended (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_values (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private def omissions : List ℕ := [397,487,499,997,1249,1279]

private def boundValue (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

private def firstFactor (q : ℕ) : ℚ := 1 + 1/(q:ℚ)

private def baseWeight (q : ℕ) : ℚ :=
  match q with
  | 3 => 4/3
  | 7 => 1242937853109/1000000000000
  | 13 => 108757062147/100000000000
  | 19 => 54851461813/50000000000
  | 31 => 1051550626413/1000000000000
  | 37 => 1042177774447/1000000000000
  | 61 => 1018689669337/1000000000000
  | 73 => 50737602177/50000000000
  | 79 => 127853966797299/125000000000000
  | 103 => 20197740113/20000000000
  | 127 => 40339031041/40000000000
  | 157 => 505023168849331/500000000000000
  | 199 => 100763847033789/100000000000000
  | 313 => 1003653639358797/1000000000000000
  | 397 => 5013001389931/5000000000000
  | 487 => 1002259190799/1000000000000
  | 499 => 250882007056057/250000000000000
  | 997 => 1001520972167779/1000000000000000
  | 1249 => 200172273262677/200000000000000
  | 1279 => 250348576470993/250000000000000
  | 1459 => 500519589043/500000000000
  | 1951 => 125072583907/125000000000
  | 1993 => 500258722069777/500000000000000
  | 1999 => 1000598135872973/1000000000000000
  | 2503 => 15632145159201/15625000000000
  | 2539 => 62537316189/62500000000
  | 2557 => 400244786633/400000000000
  | 2917 => 1000353534813/1000000000000
  | 3049 => 1000410004101/1000000000000
  | 4999 => 500103146273919/500000000000000
  | 5077 => 1000203123173/1000000000000
  | 5113 => 250055199232941/250000000000000
  | 5119 => 100020145659221/100000000000000
  | 6367 => 200032393750951/200000000000000
  | 8191 => 500093305830339/500000000000000
  | 9949 => 1000103653959111/1000000000000000
  | 12703 => 200016236362071/200000000000000
  | 12799 => 1000080572897719/1000000000000000
  | 15583 => 1000070590199/1000000000000
  | 15607 => 1000068078699/1000000000000
  | 15649 => 500033630956021/500000000000000
  | 15991 => 250024459201259/250000000000000
  | 16381 => 500032259284217/500000000000000
  | 20023 => 500028873271311/500000000000000
  | 20479 => 1000052615072889/1000000000000000
  | 24979 => 500030338610167/500000000000000
  | 25579 => 250014813475437/250000000000000
  | 29179 => 1000035342237/1000000000000
  | 31249 => 50002445432097/50000000000000
  | 31981 => 1000035299421543/1000000000000000
  | 39019 => 1000028191467/1000000000000
  | 39979 => 250007113133847/250000000000000
  | 40903 => 250006303026599/250000000000000
  | 40927 => 200007406573143/200000000000000
  | 46687 => 500011780607/500000000000
  | 49957 => 1000020642765681/1000000000000000
  | 49999 => 500010758043967/500000000000000
  | 51157 => 500010079271947/500000000000000
  | 51199 => 500017166727069/500000000000000
  | 62497 => 1000016907076863/1000000000000000
  | 63949 => 1000017846291903/1000000000000000
  | 79999 => 1000012890791171/1000000000000000
  | 81853 => 500006299404993/500000000000000
  | 81919 => 125001752773663/125000000000000
  | 97549 => 250002819099/250000000000
  | 102259 => 51130/51129
  | 102397 => 500007400766781/500000000000000
  | 125149 => 500004544587851/500000000000000
  | 126949 => 1000008123343/1000000000000
  | 127849 => 1000008066158141/1000000000000000
  | 160183 => 1000007803586841/1000000000000000
  | 163819 => 1000006295058551/1000000000000000
  | 199831 => 250001290152881/250000000000000
  | 199999 => 250001289069147/250000000000000
  | 204793 => 500002517786637/500000000000000
  | 255649 => 127825/127824
  | 255847 => 250001007682449/250000000000000
  | 262111 => 500002891194917/500000000000000
  | 312979 => 1000003359850577/1000000000000000
  | 318349 => 1000004760899061/1000000000000000
  | 319819 => 31250148521749/31250000000000
  | 319831 => 200000687863493/200000000000000
  | 327619 => 125000434002789/125000000000000
  | 409579 => 1000003784378793/1000000000000000
  | 497449 => 500001105641203/500000000000000
  | 511579 => 1000002076903333/1000000000000000
  | 511591 => 1000002208796261/1000000000000000
  | 511711 => 1000002015297821/1000000000000000
  | 524221 => 1000001967204789/1000000000000000
  | 635149 => 25000049201073/25000000000000
  | 636697 => 100000161968731/100000000000000
  | 639637 => 200000325184461/200000000000000
  | 639949 => 1000001643881131/1000000000000000
  | 655351 => 250000453746721/250000000000000
  | 799999 => 500000644532081/500000000000000
  | 819157 => 125000167855511/125000000000000
  | 999979 => 250000378914403/250000000000000
  | 1001191 => 1000001098691569/1000000000000000
  | 1023391 => 500000537429051/500000000000000
  | 1023949 => 5000005188247/5000000000000
  | 1249939 => 250000226573581/250000000000000
  | 1998949 => 1000000758211137/1000000000000000
  | 1999957 => 200000103127219/200000000000000
  | 2046349 => 1000000610844071/1000000000000000
  | 2497849 => 500000206427613/500000000000000
  | 2499949 => 1000000412508421/1000000000000000
  | 2620951 => 200000083939001/200000000000000
  | 3197449 => 1000000390936681/1000000000000000
  | 3997897 => 1000000257948119/1000000000000000
  | 3999949 => 100000025781579/100000000000000
  | 4092727 => 200000050821861/200000000000000
  | 5242807 => 1000000289086581/1000000000000000
  | 6259579 => 1000000164747503/1000000000000000
  | 6396619 => 3198310/3198309
  | 6552379 => 500000078692793/500000000000000
  | 9948979 => 4974490/4974489
  | 9999511 => 1000000106255197/1000000000000000
  | 10234207 => 1000000103818499/1000000000000000
  | 10483807 => 1000000104923719/1000000000000000
  | 10485613 => 1000000098349043/1000000000000000
  | 12798979 => 500000040628241/500000000000000
  | 13105549 => 1000000078688043/1000000000000000
  | 13107019 => 500000039339609/500000000000000
  | _ => boundValue q

private def weight (missing q : ℕ) : ℚ :=
  if missing=397 ∧ q=199 then 1005187908296237/1000000000000000 else
  if missing=397 ∧ q=397 then 200520193719/200000000000 else
  if missing=397 ∧ q=12703 then 1000081870683/1000000000000 else
  if missing=487 ∧ q=31 then 1049789556727607/1000000000000000 else
  if missing=487 ∧ q=61 then 1016983633079869/1000000000000000 else
  if missing=997 ∧ q=499 then 200413352539613/200000000000000 else
  if missing=997 ∧ q=997 then 1001520972169/1000000000000 else
  if missing=997 ∧ q=1993 then 50025872207/50000000000 else
  baseWeight q

private def specials : List ℕ := [3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487, 499, 997, 1249, 1279, 1459, 1951, 1993, 1999, 2503, 2539, 2557, 2917, 3049, 4999, 5077, 5113, 5119, 6367, 8191, 9949, 12703, 12799, 15583, 15607, 15649, 15991, 16381, 20023, 20479, 24979, 25579, 29179, 31249, 31981, 39019, 39979, 40903, 40927, 46687, 49957, 49999, 51157, 51199, 62497, 63949, 79999, 81853, 81919, 97549, 102259, 102397, 125149, 126949, 127849, 160183, 163819, 199831, 199999, 204793, 255649, 255847, 262111, 312979, 318349, 319819, 319831, 327619, 409579, 497449, 511579, 511591, 511711, 524221, 635149, 636697, 639637, 639949, 655351, 799999, 819157, 999979, 1001191, 1023391, 1023949, 1249939, 1998949, 1999957, 2046349, 2497849, 2499949, 2620951, 3197449, 3997897, 3999949, 4092727, 5242807, 6259579, 6396619, 6552379, 9948979, 9999511, 10234207, 10483807, 10485613, 12798979, 13105549, 13107019]

private structure ParentRow where
  child : ℕ
  tests : List (ℕ × ℕ)

-- Each pair lists a small multiplier and, if used, a proper divisor of the resulting parent.
private def parentTable : List ParentRow := [
  ⟨61, [(2,11), (4,3), (8,0), (10,3), (16,3), (20,23), (32,0), (40,3), (50,0)]⟩,
  ⟨73, [(2,5), (4,3), (8,11), (10,3), (16,3), (20,0), (32,5), (40,3), (50,41)]⟩,
  ⟨127, [(2,11), (4,3), (8,5), (10,3), (16,3), (20,0), (32,17), (40,3), (50,7)]⟩,
  ⟨199, [(2,0), (4,3), (8,37), (10,3), (16,3), (20,23), (32,0), (40,3), (50,0)]⟩,
  ⟨313, [(2,5), (4,3), (8,0), (10,3), (16,3), (20,11), (32,5), (40,3), (50,0)]⟩,
  ⟨397, [(2,13), (4,3), (8,5), (10,3), (16,3), (20,17), (32,0), (40,3), (50,23)]⟩,
  ⟨487, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,0), (32,0), (40,3), (50,13)]⟩,
  ⟨499, [(2,0), (4,3), (8,13), (10,3), (16,3), (20,17), (32,7), (40,3), (50,61)]⟩,
  ⟨997, [(2,0), (4,3), (8,5), (10,3), (16,3), (20,127), (32,61), (40,3), (50,79)]⟩,
  ⟨1249, [(2,11), (4,3), (8,97), (10,3), (16,3), (20,0), (32,17), (40,3), (50,197)]⟩,
  ⟨1279, [(2,0), (4,3), (8,13), (10,3), (16,3), (20,0), (32,0), (40,3), (50,0)]⟩,
  ⟨1459, [(2,0), (4,3), (8,11), (10,3), (16,3), (20,0), (32,0), (40,3), (50,0)]⟩,
  ⟨1951, [(2,47), (4,3), (8,0), (10,3), (16,3), (20,0), (32,149), (40,3), (50,0)]⟩,
  ⟨1993, [(2,5), (4,3), (8,107), (10,3), (16,3), (20,23), (32,5), (40,3), (50,11)]⟩,
  ⟨1999, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,0), (32,47), (40,3), (50,127)]⟩,
  ⟨2503, [(2,5), (4,3), (8,0), (10,3), (16,3), (20,113), (32,5), (40,3), (50,0)]⟩,
  ⟨2539, [(2,0), (4,3), (8,19), (10,3), (16,3), (20,17), (32,113), (40,3), (50,0)]⟩,
  ⟨2557, [(2,0), (4,3), (8,5), (10,3), (16,3), (20,11), (32,7), (40,3), (50,0)]⟩,
  ⟨2917, [(2,19), (4,3), (8,5), (10,3), (16,3), (20,227), (32,269), (40,3), (50,11)]⟩,
  ⟨3049, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,17), (32,43), (40,3), (50,11)]⟩,
  ⟨4999, [(2,13), (4,3), (8,7), (10,3), (16,3), (20,11), (32,347), (40,3), (50,7)]⟩,
  ⟨5077, [(2,11), (4,3), (8,5), (10,3), (16,3), (20,59), (32,7), (40,3), (50,97)]⟩,
  ⟨5113, [(2,5), (4,3), (8,0), (10,3), (16,3), (20,0), (32,5), (40,3), (50,0)]⟩,
  ⟨5119, [(2,29), (4,3), (8,31), (10,3), (16,3), (20,37), (32,7), (40,3), (50,19)]⟩,
  ⟨6367, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,29), (32,73), (40,3), (50,0)]⟩,
  ⟨8191, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,0), (32,0), (40,3), (50,7)]⟩,
  ⟨9949, [(2,101), (4,3), (8,19), (10,3), (16,3), (20,11), (32,7), (40,3), (50,0)]⟩,
  ⟨12703, [(2,5), (4,3), (8,151), (10,3), (16,3), (20,13), (32,5), (40,3), (50,0)]⟩,
  ⟨12799, [(2,11), (4,3), (8,17), (10,3), (16,3), (20,43), (32,29), (40,3), (50,0)]⟩,
  ⟨15583, [(2,5), (4,3), (8,7), (10,3), (16,3), (20,0), (32,5), (40,3), (50,7)]⟩,
  ⟨15607, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,31), (32,0), (40,3), (50,19)]⟩,
  ⟨15649, [(2,7), (4,3), (8,11), (10,3), (16,3), (20,0), (32,571), (40,3), (50,29)]⟩,
  ⟨15991, [(2,0), (4,3), (8,19), (10,3), (16,3), (20,0), (32,0), (40,3), (50,23)]⟩,
  ⟨16381, [(2,181), (4,3), (8,7), (10,3), (16,3), (20,0), (32,19), (40,3), (50,7)]⟩,
  ⟨20023, [(2,5), (4,3), (8,0), (10,3), (16,3), (20,43), (32,5), (40,3), (50,491)]⟩,
  ⟨20479, [(2,7), (4,3), (8,173), (10,3), (16,3), (20,0), (32,67), (40,3), (50,0)]⟩,
  ⟨24979, [(2,0), (4,3), (8,0), (10,3), (16,3), (20,17), (32,29), (40,3), (50,13)]⟩,
  ⟨25579, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,0), (32,449), (40,3), (50,7)]⟩,
  ⟨29179, [(2,13), (4,3), (8,11), (10,3), (16,3), (20,23), (32,61), (40,3), (50,353)]⟩,
  ⟨31249, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,23), (32,31), (40,3), (50,7)]⟩,
  ⟨31981, [(2,167), (4,3), (8,0), (10,3), (16,3), (20,37), (32,0), (40,3), (50,197)]⟩,
  ⟨39019, [(2,73), (4,3), (8,7), (10,3), (16,3), (20,0), (32,431), (40,3), (50,7)]⟩,
  ⟨39979, [(2,37), (4,3), (8,0), (10,3), (16,3), (20,11), (32,7), (40,3), (50,0)]⟩,
  ⟨40903, [(2,5), (4,3), (8,13), (10,3), (16,3), (20,11), (32,5), (40,3), (50,101)]⟩,
  ⟨40927, [(2,0), (4,3), (8,5), (10,3), (16,3), (20,19), (32,17), (40,3), (50,0)]⟩,
  ⟨46687, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,0), (32,31), (40,3), (50,47)]⟩,
  ⟨49957, [(2,11), (4,3), (8,5), (10,3), (16,3), (20,277), (32,13), (40,3), (50,0)]⟩,
  ⟨49999, [(2,19), (4,3), (8,53), (10,3), (16,3), (20,0), (32,113), (40,3), (50,0)]⟩,
  ⟨51157, [(2,101), (4,3), (8,5), (10,3), (16,3), (20,13), (32,557), (40,3), (50,7)]⟩,
  ⟨51199, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,11), (32,199), (40,3), (50,7)]⟩,
  ⟨62497, [(2,11), (4,3), (8,5), (10,3), (16,3), (20,0), (32,31), (40,3), (50,7)]⟩,
  ⟨63949, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,13), (32,61), (40,3), (50,0)]⟩,
  ⟨79999, [(2,193), (4,3), (8,11), (10,3), (16,3), (20,919), (32,631), (40,3), (50,0)]⟩,
  ⟨81853, [(2,5), (4,3), (8,13), (10,3), (16,3), (20,19), (32,5), (40,3), (50,11)]⟩,
  ⟨81919, [(2,19), (4,3), (8,0), (10,3), (16,3), (20,109), (32,127), (40,3), (50,11)]⟩,
  ⟨97549, [(2,7), (4,3), (8,167), (10,3), (16,3), (20,0), (32,19), (40,3), (50,23)]⟩,
  ⟨102259, [(2,0), (4,3), (8,61), (10,3), (16,3), (20,19), (32,251), (40,3), (50,0)]⟩,
  ⟨102397, [(2,0), (4,3), (8,5), (10,3), (16,3), (20,17), (32,131), (40,3), (50,7)]⟩,
  ⟨125149, [(2,229), (4,3), (8,0), (10,3), (16,3), (20,1373), (32,13), (40,3), (50,11)]⟩,
  ⟨126949, [(2,7), (4,3), (8,31), (10,3), (16,3), (20,29), (32,967), (40,3), (50,743)]⟩,
  ⟨127849, [(2,13), (4,3), (8,7), (10,3), (16,3), (20,23), (32,673), (40,3), (50,7)]⟩,
  ⟨160183, [(2,5), (4,3), (8,0), (10,3), (16,3), (20,29), (32,5), (40,3), (50,0)]⟩,
  ⟨163819, [(2,47), (4,3), (8,11), (10,3), (16,3), (20,19), (32,787), (40,3), (50,13)]⟩,
  ⟨199831, [(2,79), (4,3), (8,617), (10,3), (16,3), (20,11), (32,7), (40,3), (50,19)]⟩,
  ⟨199999, [(2,13), (4,3), (8,37), (10,3), (16,3), (20,1361), (32,7), (40,3), (50,31)]⟩,
  ⟨204793, [(2,5), (4,3), (8,7), (10,3), (16,3), (20,41), (32,5), (40,3), (50,7)]⟩,
  ⟨255649, [(2,0), (4,3), (8,0), (10,3), (16,3), (20,0), (32,7), (40,3), (50,47)]⟩,
  ⟨255847, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,1277), (32,23), (40,3), (50,109)]⟩,
  ⟨262111, [(2,0), (4,3), (8,13), (10,3), (16,3), (20,41), (32,137), (40,3), (50,0)]⟩,
  ⟨312979, [(2,17), (4,3), (8,11), (10,3), (16,3), (20,0), (32,7), (40,3), (50,0)]⟩,
  ⟨318349, [(2,0), (4,3), (8,13), (10,3), (16,3), (20,29), (32,167), (40,3), (50,23)]⟩,
  ⟨319819, [(2,0), (4,3), (8,17), (10,3), (16,3), (20,11), (32,0), (40,3), (50,13)]⟩,
  ⟨319831, [(2,11), (4,3), (8,7), (10,3), (16,3), (20,0), (32,1381), (40,3), (50,7)]⟩,
  ⟨327619, [(2,11), (4,3), (8,0), (10,3), (16,3), (20,0), (32,0), (40,3), (50,13)]⟩,
  ⟨409579, [(2,0), (4,3), (8,17), (10,3), (16,3), (20,11), (32,7), (40,3), (50,0)]⟩,
  ⟨497449, [(2,19), (4,3), (8,7), (10,3), (16,3), (20,0), (32,1117), (40,3), (50,7)]⟩,
  ⟨511579, [(2,67), (4,3), (8,17), (10,3), (16,3), (20,709), (32,0), (40,3), (50,11)]⟩,
  ⟨511591, [(2,71), (4,3), (8,0), (10,3), (16,3), (20,13), (32,719), (40,3), (50,53)]⟩,
  ⟨511711, [(2,7), (4,3), (8,13), (10,3), (16,3), (20,239), (32,19), (40,3), (50,11)]⟩,
  ⟨524221, [(2,17), (4,3), (8,41), (10,3), (16,3), (20,11), (32,1447), (40,3), (50,97)]⟩,
  ⟨635149, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,0), (32,43), (40,3), (50,0)]⟩,
  ⟨636697, [(2,11), (4,3), (8,5), (10,3), (16,3), (20,53), (32,43), (40,3), (50,67)]⟩,
  ⟨639637, [(2,113), (4,3), (8,5), (10,3), (16,3), (20,31), (32,13), (40,3), (50,0)]⟩,
  ⟨639949, [(2,19), (4,3), (8,757), (10,3), (16,3), (20,0), (32,7), (40,3), (50,11)]⟩,
  ⟨655351, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,0), (32,19), (40,3), (50,0)]⟩,
  ⟨799999, [(2,7), (4,3), (8,13), (10,3), (16,3), (20,1511), (32,37), (40,3), (50,11)]⟩,
  ⟨819157, [(2,19), (4,3), (8,5), (10,3), (16,3), (20,0), (32,0), (40,3), (50,191)]⟩,
  ⟨999979, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,127), (32,89), (40,3), (50,7)]⟩,
  ⟨1001191, [(2,43), (4,3), (8,601), (10,3), (16,3), (20,0), (32,7), (40,3), (50,1543)]⟩,
  ⟨1023391, [(2,11), (4,3), (8,13), (10,3), (16,3), (20,0), (32,17), (40,3), (50,23)]⟩,
  ⟨1023949, [(2,23), (4,3), (8,883), (10,3), (16,3), (20,19), (32,0), (40,3), (50,0)]⟩,
  ⟨1249939, [(2,83), (4,3), (8,0), (10,3), (16,3), (20,13), (32,29), (40,3), (50,2551)]⟩,
  ⟨1998949, [(2,0), (4,3), (8,7), (10,3), (16,3), (20,937), (32,0), (40,3), (50,7)]⟩,
  ⟨1999957, [(2,17), (4,3), (8,5), (10,3), (16,3), (20,23), (32,13), (40,3), (50,7)]⟩,
  ⟨2046349, [(2,7), (4,3), (8,0), (10,3), (16,3), (20,41), (32,17), (40,3), (50,13)]⟩,
  ⟨2497849, [(2,7), (4,3), (8,23), (10,3), (16,3), (20,971), (32,61), (40,3), (50,11)]⟩,
  ⟨2499949, [(2,7), (4,3), (8,73), (10,3), (16,3), (20,367), (32,307), (40,3), (50,131)]⟩,
  ⟨2620951, [(2,7), (4,3), (8,103), (10,3), (16,3), (20,0), (32,0), (40,3), (50,29)]⟩,
  ⟨3197449, [(2,23), (4,3), (8,0), (10,3), (16,3), (20,59), (32,283), (40,3), (50,11)]⟩,
  ⟨3997897, [(2,13), (4,3), (8,5), (10,3), (16,3), (20,1831), (32,641), (40,3), (50,7)]⟩,
  ⟨3999949, [(2,439), (4,3), (8,13), (10,3), (16,3), (20,6779), (32,7), (40,3), (50,4079)]⟩,
  ⟨4092727, [(2,29), (4,3), (8,5), (10,3), (16,3), (20,13), (32,7), (40,3), (50,0)]⟩,
  ⟨5242807, [(2,0), (4,3), (8,5), (10,3), (16,3), (20,67), (32,13), (40,3), (50,101)]⟩,
  ⟨6259579, [(2,7), (4,3), (8,11), (10,3), (16,3), (20,29), (32,47), (40,3), (50,2333)]⟩,
  ⟨6396619, [(2,0), (4,3), (8,0), (10,3), (16,3), (20,0), (32,19), (40,3), (50,0)]⟩,
  ⟨6552379, [(2,79), (4,3), (8,7), (10,3), (16,3), (20,13), (32,43), (40,3), (50,7)]⟩,
  ⟨9948979, [(2,0), (4,3), (8,11), (10,3), (16,3), (20,0), (32,743), (40,3), (50,2441)]⟩,
  ⟨9999511, [(2,7), (4,3), (8,2039), (10,3), (16,3), (20,11), (32,0), (40,3), (50,6221)]⟩,
  ⟨10234207, [(2,7), (4,3), (8,5), (10,3), (16,3), (20,11), (32,0), (40,3), (50,181)]⟩,
  ⟨10483807, [(2,17), (4,3), (8,5), (10,3), (16,3), (20,0), (32,0), (40,3), (50,7213)]⟩,
  ⟨10485613, [(2,5), (4,3), (8,89), (10,3), (16,3), (20,101), (32,5), (40,3), (50,31)]⟩,
  ⟨12798979, [(2,7), (4,3), (8,107), (10,3), (16,3), (20,37), (32,13), (40,3), (50,0)]⟩,
  ⟨13105549, [(2,11), (4,3), (8,499), (10,3), (16,3), (20,13), (32,7), (40,3), (50,787)]⟩,
  ⟨13107019, [(2,107), (4,3), (8,89), (10,3), (16,3), (20,151), (32,7), (40,3), (50,11)]⟩,
]

private theorem omissions_cases {omitted : ℕ} (h : omitted ∈ omissions) :
    omitted = 397 ∨ omitted = 487 ∨ omitted = 499 ∨ omitted=997 ∨ omitted=1249 ∨ omitted=1279 := by
  simpa only [omissions,List.mem_cons,List.mem_nil_iff,or_false] using h

private def shapeCheck (omitted c : ℕ) : Bool :=
  decide (firstFactor c ≤ weight omitted c ∧ weight omitted c ≤ boundValue c)

set_option maxRecDepth 16000 in
private theorem shapesChecked {omitted : ℕ} (h : omitted ∈ omissions) :
    specials.all (shapeCheck omitted) = true := by
  rcases omissions_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem weightDefault {omitted c : ℕ} (h : c ∉ specials) :
    weight omitted c = boundValue c := by
  simp only [specials,List.mem_cons,List.mem_nil_iff,or_false,not_or] at h
  simp_all [weight,baseWeight]

private theorem shape {omitted c : ℕ} (hm : omitted ∈ omissions) (h : c.Prime) :
    firstFactor c ≤ weight omitted c ∧ weight omitted c ≤ boundValue c := by
  by_cases hc : c ∈ specials
  · exact of_decide_eq_true (List.all_eq_true.mp (shapesChecked hm) _ hc)
  rw [weightDefault hc]
  exact ⟨one_add_le_B h.two_le,le_rfl⟩

private def edgeCheck (omitted c p witness : ℕ) : Bool :=
  decide (p = omitted ∨ (1 < witness ∧ witness < p ∧ witness ∣ p) ∨
    firstFactor c * weight omitted p ≤ weight omitted c)

private def rowCheck (omitted : ℕ) (row : ParentRow) : Bool :=
  decide (firstFactor row.child * boundValue (row.child*64-1) ≤ weight omitted row.child) &&
  (row.tests.map Prod.fst == [2,4,8,10,16,20,32,40,50]) &&
  row.tests.all (fun (k,d) => edgeCheck omitted row.child (row.child*k-1) d)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rowsChecked {omitted : ℕ} (hm : omitted ∈ omissions) :
    parentTable.all (rowCheck omitted) = true := by
  rcases omissions_cases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem shapeRow {c : ℕ} (h : c ∈ specials) :
    c ∈ ([3,7,13,19,31,37,79,103,157] : List ℕ) ∨ c ∈ parentTable.map (·.child) := by
  have covered : specials.all (fun c =>
      ([3,7,13,19,31,37,79,103,157] : List ℕ).contains c ||
        (parentTable.map (·.child)).contains c) = true := by decide +kernel
  simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp covered c h

private theorem rowAdvance {omitted p c : ℕ} (hm : omitted ∈ omissions)
    (htab : c ∈ parentTable.map (·.child)) (hc : c.Prime)
    (hp : p.Prime) (hd : c ∣ p+1) (hno : p ≠ omitted)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f) :
    firstFactor c * weight omitted p ≤ weight omitted c := by
  obtain ⟨row,hrow,eq⟩ := List.mem_map.mp htab
  have step := List.all_eq_true.mp (rowsChecked hm) row hrow
  simp only [rowCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at step
  rcases step with ⟨⟨far,keys⟩,small⟩
  have big : 31 < c := by
    have cover : parentTable.all (fun row => decide (31<row.child)) = true := by decide +kernel
    exact eq ▸ of_decide_eq_true (List.all_eq_true.mp cover row hrow)
  have upper := (shape hm hp).2
  by_cases hlt : p+1 < c*64
  · have odd := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
    obtain ⟨k,hk,hpk⟩ := kform big odd hp hd least hlt
    rw [← keys] at hk
    obtain ⟨⟨k',d⟩,hdrow,mult⟩ := List.mem_map.mp hk
    change k' = k at mult
    subst k'
    have pval : p=c*k-1 := by omega
    have check := List.all_eq_true.mp small (k,d) hdrow
    change edgeCheck omitted row.child (row.child*k-1) d = true at check
    rw [eq,←pval] at check
    rcases of_decide_eq_true check with bad | ⟨lo,hi,dvd⟩ | good
    · exact (hno bad).elim
    · rcases (Nat.dvd_prime hp).mp dvd with one | whole <;> omega
    · exact good
  · rw [eq] at far
    exact far_step (c:=c) (N:=c*64-1) (by omega) (by omega) upper far

private def exceptional : Finset ℕ := {3,7,13,19,31,37,79,103,157}

private theorem specialAdvance {P : Finset ℕ} {omitted p c : ℕ}
    (hm : omitted ∈ omissions) (hc : c ∈ exceptional)
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v=313) :
    firstFactor c * weight omitted p ≤ weight omitted c := by
  have upper := (shape hm hp).2
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 hd).elim
  · rcases nx7_no3 hp hd h3 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=7) (N:=97) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have no7 : ¬7 ∣ p+1 := by
      intro h
      have := least 7 (by decide) (by decide) (by decide) h
      omega
    rcases nx13_no37 hp hd h3 no7 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=13) (N:=337) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases nx19_no3 hp hd h3 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=19) (N:=151) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases nx31_no3 hp hd h3 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=31) (N:=433) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases nx37_no3 hp hd h3 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=37) (N:=739) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases nx79_no3 hp hd h3 with rfl | far
    · rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · apply far_step (c:=79) (N:=631) (by decide) far upper
      rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · apply far_step (c:=103) (N:=11329) (by decide) (h103 p present hd) upper
    rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have eq := h157 p present hd
    subst p
    rcases omissions_cases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem advance {P : Finset ℕ} {omitted p c : ℕ}
    (hm : omitted ∈ omissions) (no : omitted ∉ P)
    (hp : p.Prime) (hc : c.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (different : weight omitted c ≠ boundValue c)
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v=313) :
    firstFactor c * weight omitted p ≤ weight omitted c := by
  have isSpecial : c ∈ specials := by by_contra h; exact different (weightDefault h)
  rcases shapeRow isSpecial with small | big
  · exact specialAdvance hm (by simpa [exceptional] using small) hp hd h3 least present h103 h157
  · exact rowAdvance hm big hc hp hd (fun eq => no (eq ▸ present)) least

private theorem impossible {m e : ℕ} {P : Finset ℕ} {omitted : ℕ} (known : omitted ∈ omissions)
    (no : omitted ∉ P) (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → v=313) : False := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  obtain ⟨L,hLP,leaf,main⟩ := master_gen hP (hK5 e) hK0 E (weight omitted)
    (fun p hp => shape known (hP p hp).1)
    (fun p hp c hc hd least different => advance known no (hP p hp).1 (hP c hc).1 hd (h3cl p hp)
      least different hp h103 h157)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5 :=
    fun q hq c prime n2 dvd => Finset.mem_singleton.mp (leaf q hq c prime n2 dvd)
  have pos (p : ℕ) (hp : p ∈ P) : 0 < weight omitted p :=
    lt_of_lt_of_le (by unfold firstFactor; positivity) (shape known (hP p hp).1).1
  have hm := mersenne_bound_extended (weight omitted) (L.filter (fun q => ¬5 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf5 q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨pos q (hLP (Finset.mem_filter.mp hq).1),
      (shape known (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩) (by rcases omissions_cases known with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  set S := L.filter (fun x => 5 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
    intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (hleaf5 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP q (hLP hqL)).1.odd_of_ne_two (hP q (hLP hqL)).2
      have h5o : Odd (5 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
      rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
        (Nat.prime_five.dvd_of_dvd_pow (hkj ▸ hq5)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hW : ∀ q ∈ leafSet, 1 ≤ weight omitted q := by
    intro q hq
    have check : ∀ q ∈ leafSet, q.Prime := by
      intro q hq
      simp only [leafSet,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num
    have h1 : 1 ≤ firstFactor q := by unfold firstFactor; apply le_add_of_nonneg_right; positivity
    exact h1.trans (shape known (check q hq)).1
  have hz := five_leaves (S:=S) (β:=weight omitted) omitted
    (fun ho => no (hLP (Finset.mem_filter.mp ho).1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape known (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform hW
  have hprodW : (0:ℚ) ≤ ∏ q ∈ leafSet.erase omitted, weight omitted q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q (Finset.mem_of_mem_erase hq)))
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by rcases omissions_cases known with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
  have product : (∏ q ∈ L, weight omitted q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), weight omitted q) *
      ∏ q ∈ S, weight omitted q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) (weight omitted), mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
      ((weight omitted 3 * weight omitted 7 * weight omitted 31 * weight omitted 127 * weight omitted 8191) * (32768 / 32767) *
        ((∏ q ∈ leafSet.erase omitted, weight omitted q) * tailFactor)) < 2 := by
    rcases omissions_cases known with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (mul_nonneg (by rcases omissions_cases known with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel) (mul_nonneg hprodW (by norm_num [tailFactor]))) hnum


private def forced : Finset ℕ := {199,397,487,499,997,1249,1279}

/-- The 313 branch forces seven further simple primes once the binary exponent reaches 20. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 → Odd (n.factorization 5) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v) →
    (∀ v ∈ P, 157 ∣ v+1 → v=313) →
    20 ≤ padicValNat 2 n → forced ⊆ P

theorem verified_support : H1 := by
  intro n h sole he oddE P p103 p157 hm
  obtain ⟨hp, _, E⟩ := setup h sole
  have hfacts := facts hp (hK5 (n.factorization 5)) E
  have h3K : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (e := n.factorization 5)
        (by rw [mul_one]; exact Nat.odd_iff.mp oddE))
  have h3cl := hfacts.2.2.2.2.2.2.2 3 (by norm_num) (by norm_num) (by decide) h3K
  have extra {q : ℕ} (known : q ∈ omissions) : q ∈ P := by
    by_contra absent
    exact impossible known absent he hm hp E h3cl p103 p157
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | others
  · exact hfacts.1 199 (by norm_num) (by norm_num) (by decide) 397 (extra (by decide)) (by decide)
  · exact extra (by simpa [forced,omissions] using others)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({3, 5, 7, 13, 17, 23, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 19, 31, 37, 61, 73, 79} : Finset ℕ), p ∣ n) →
    103 ∣ n → 157 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 5^(n.factorization 5)+1 →
      ∃ r : ℕ, r.Prime ∧ 307 ≤ r ∧ r ∣ n.factorization 5 ∧ 6*r ∣ q-1 ∧ 1843 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ∣ 2^(padicValNat 2 n)+1 →
      ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ padicValNat 2 n ∧ 12*r ∣ q-1 ∧ 229 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
    (∃ p ∈ P, ∃ r ∈ P, 103 ∣ p+1 ∧ 157 ∣ r+1 ∧
      (∀ v ∈ P, 103 ∣ v+1 → v=p) ∧ (∀ v ∈ P, 157 ∣ v+1 → v=r) ∧
      p≠r ∧ 11329 ≤ p ∧ r=313) → forced ⊆ P → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H3 := by
  intro support ⟨A,bound⟩
  refine ⟨max 19 A, ?_⟩
  intro n h sole he oddE residues avoid bits disabled required h103 h157 seedFive seedTwo P suppliers
  by_cases large : 20 ≤ padicValNat 2 n
  · obtain ⟨p, hpP, r, hrP, h103p, h157r, u103, u157, distinct, hp32, r313⟩ := suppliers
    have extra := support n h sole he oddE
      (fun v hv hd => by rw [u103 v hv hd]; exact hp32)
      (fun v hv hd => (u157 v hv hd).trans r313) large
    exact (bound n h sole he oddE residues avoid bits disabled required h103 h157 seedFive seedTwo
      ⟨p, hpP, r, hrP, h103p, h157r, u103, u157, distinct, hp32, r313⟩ extra).trans
      (le_max_right _ _)
  · exact (show padicValNat 2 n ≤ 19 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H3_R1
