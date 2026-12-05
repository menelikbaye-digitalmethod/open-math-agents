import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R2.H1.R1.H4
-- Credit: @AllInStride. The forest argument, the Mersenne estimate and the row and box telescoping lemmas are
-- @DPS0340's (reduction ...R1.H1.R2); the leaf rectangle follows @hkvst's proof of ...R1.H1.R2.H3; the supplier
-- floors used here are the hypotheses of @jaredwilder's reduction ...R1.H1.R2.H1.R1.
-- New here: successor chains are followed three levels deep. A simple prime p whose least odd prime factor of
-- p + 1 (other than 5) is c, with p + 1 < 64 c, has p + 1 = c * k with k in {2,4,8,10,16,20,32,40,50}; each
-- such candidate is either listed as a successor or composite. The resulting weights bound the abundance by
-- 1.997784, below 2, once the 2-adic valuation is at least 20.

namespace ChainDepth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def Least (c p : ℕ) : Prop := ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5} : Finset ℕ) → f ∣ p + 1 → c ≤ f

theorem smooth64 : ∀ k : Fin 64, k.val % 2 = 0 →
    (∀ f ∈ ([3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), ¬ f ∣ k.val) →
    k.val ∈ ([2, 4, 8, 10, 16, 20, 32, 40, 50] : List ℕ) := by decide

/-- A successor below 64 c of a prime c > 31 is c * k - 1 with k even and 5-smooth. -/
theorem kform {c p : ℕ} (hc : 31 < c) (hodd : c % 2 = 1) (hp : p.Prime) (hd : c ∣ p + 1)
    (least : Least c p)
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

def leafSet : Finset ℕ := {19, 79, 199, 1279, 5119, 12799, 51199, 499, 1999, 1249, 4999, 79999}

def tailFactor : ℚ :=
  (10240/10238)*(51200/51198)*(256000/255998)*(1280000/1279998)*(3125/3122)

/-- The prime leaves 2^k 5^j - 1 in the rectangle k ≤ 11, j ≤ 4 lie in leafSet; the complement is
telescoped row by row (after @hkvst). -/
theorem five_leaves {S : Finset ℕ} {β : ℕ → ℚ}
    (pr : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*5^j)
    (hW : ∀ q ∈ leafSet, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ leafSet, β q) * tailFactor := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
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
  let T := S.filter (fun q => j q ≤ 4)
  let A := T.filter (fun q => k q ≤ 11)
  let B := T.filter (fun q => ¬ k q ≤ 11)
  let C := S.filter (fun q => ¬ j q ≤ 4)
  have inT {q} (h : q ∈ T) : q ∈ S := (Finset.mem_filter.mp h).1
  have inA {q} (h : q ∈ A) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inB {q} (h : q ∈ B) : q ∈ S := inT (Finset.mem_filter.mp h).1
  have inC {q} (h : q ∈ C) : q ∈ S := (Finset.mem_filter.mp h).1
  have cells : ∀ a : Fin 12, ∀ b : Fin 5, 1 ≤ a.val → 1 ≤ b.val →
      let t := 2^a.val*5^b.val-1
      t ∈ leafSet ∨ ∃ d : Fin 32, 1 < d.val ∧ d.val < t ∧ d.val ∣ t := by decide +kernel
  have sub : A ⊆ leafSet := by
    intro q hq
    obtain ⟨x,lo⟩ := Finset.mem_filter.mp hq
    have hi : j q ≤ 4 := (Finset.mem_filter.mp x).2
    obtain ⟨hk,hj,eq⟩ := coord q (inA hq)
    have arg := cells ⟨k q,by omega⟩ ⟨j q,by omega⟩ hk hj
    dsimp only at arg
    rw [← eq,Nat.add_sub_cancel] at arg
    rcases arg with member | ⟨d, hd, hlt, hdvd⟩
    · exact member
    · rcases (pr q (inA hq)).eq_one_or_self_of_dvd d.val hdvd with one | same <;> omega
  have boundA : ∏ q ∈ A, β q ≤ ∏ q ∈ leafSet, β q :=
    prod_subset_one_le sub (fun q hq => (hβ q (inA hq)).1) hW
  let J : Finset ℕ := {1,2,3,4}
  let bound (d : ℕ) : ℚ := (2^11*5^d)/(2^11*5^d-2)
  have inJ : ∀ q ∈ B, j q ∈ J := by
    intro q hq
    have lo := (coord q (inB hq)).2.1
    have hi : j q ≤ 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    simp only [J,Finset.mem_insert,Finset.mem_singleton]
    omega
  have band (d : ℕ) (hd : d ∈ J) : ∏ q ∈ B.filter (fun q => j q = d), β q ≤ bound d := by
    have hd1 : 1 ≤ d := by
      simp only [J,Finset.mem_insert,Finset.mem_singleton] at hd
      omega
    apply leaf5_fixed_j_bound (k0:=12) (j:=d) (by decide) hd1
    · intro q hq; exact hβ q (inB (Finset.mem_filter.mp hq).1)
    · intro q hq
      obtain ⟨qb,eq⟩ := Finset.mem_filter.mp hq
      have large : ¬ k q ≤ 11 := (Finset.mem_filter.mp qb).2
      exact ⟨k q,by omega,by simpa [eq] using (coord q (inB qb)).2.2⟩
  have boundB : ∏ q ∈ B, β q ≤ (10240/10238)*(51200/51198)*(256000/255998)*(1280000/1279998) := by
    rw [← Finset.prod_fiberwise_of_maps_to inJ β]
    calc
      _ ≤ ∏ d ∈ J, bound d := Finset.prod_le_prod
        (fun d _ => Finset.prod_nonneg fun q hq => (hβ q (inB (Finset.mem_filter.mp hq).1)).1) band
      _ = _ := by norm_num [J,bound,Finset.prod_insert]
  have boundC : ∏ q ∈ C, β q ≤ 3125/3122 := by
    have h := leaf5_box_bound (j0:=5) (by decide) C β
      (fun q hq => hβ q (inC hq)) (fun q hq => by
        obtain ⟨hk,_,eq⟩ := coord q (inC hq)
        have high : ¬ j q ≤ 4 := (Finset.mem_filter.mp hq).2
        exact ⟨k q,j q,hk,by omega,eq⟩)
    convert h using 1 <;> norm_num
  have hB0 := Finset.prod_nonneg (fun q (hq : q ∈ B) => (hβ q (inB hq)).1)
  have hC0 := Finset.prod_nonneg (fun q (hq : q ∈ C) => (hβ q (inC hq)).1)
  have hW0 : (0:ℚ) ≤ ∏ q ∈ leafSet, β q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have hAB := mul_le_mul boundA boundB hB0 hW0
  have hABC := mul_le_mul hAB boundC hC0 (mul_nonneg hW0 (by norm_num))
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => j q ≤ 4) β,
      ← Finset.prod_filter_mul_prod_filter_not T (fun q => k q ≤ 11) β]
  exact hABC.trans_eq (by dsimp [tailFactor]; ring)

def weight (p : ℕ) : ℚ :=
  if p = 3 then 4/3 else
  if p = 7 then 1242937853109/1000000000000 else
  if p = 13 then 108757062147/100000000000 else
  if p = 19 then 54851461813/50000000000 else
  if p = 31 then 1051550626413/1000000000000 else
  if p = 37 then 1042177774447/1000000000000 else
  if p = 61 then 1018689669337/1000000000000 else
  if p = 73 then 50737602177/50000000000 else
  if p = 79 then 203902827559/200000000000 else
  if p = 103 then 20197740113/20000000000 else
  if p = 127 then 40339031041/40000000000 else
  if p = 157 then 3932696137/3906250000 else
  if p = 199 then 503819582209/500000000000 else
  if p = 397 then 200520193719/200000000000 else
  if p = 487 then 1002259190799/1000000000000 else
  if p = 499 then 501764014113/500000000000 else
  if p = 997 then 1001520972169/1000000000000 else
  if p = 1249 then 1000861541617/1000000000000 else
  if p = 1279 then 100141802357/100000000000 else
  if p = 1459 then 500519589043/500000000000 else
  if p = 1951 then 125072583907/125000000000 else
  if p = 1993 then 50025872207/50000000000 else
  if p = 1999 then 1000601924597/1000000000000 else
  if p = 2539 then 62537316189/62500000000 else
  if p = 2557 then 1000635665739/1000000000000 else
  if p = 2917 then 1000353534813/1000000000000 else
  if p = 3049 then 1000410004101/1000000000000 else
  if p = 4999 then 250051573137/250000000000 else
  if p = 5077 then 1000203123173/1000000000000 else
  if p = 5113 then 1000244486823/1000000000000 else
  if p = 5119 then 1000201456593/1000000000000 else
  if p = 6367 then 50008167163/50000000000 else
  if p = 9949 then 25002591349/25000000000 else
  if p = 12703 then 1000081870683/1000000000000 else
  if p = 12799 then 500040286449/500000000000 else
  if p = 15583 then 1000070590199/1000000000000 else
  if p = 15607 then 1000068078699/1000000000000 else
  if p = 15991 then 500050811817/500000000000 else
  if p = 24979 then 1000060852383/1000000000000 else
  if p = 25579 then 500029626951/500000000000 else
  if p = 29179 then 1000035342237/1000000000000 else
  if p = 31981 then 1000039086013/1000000000000 else
  if p = 39019 then 1000028191467/1000000000000 else
  if p = 39979 then 125003556567/125000000000 else
  if p = 40927 then 500018516433/500000000000 else
  if p = 46687 then 500011780607/500000000000 else
  if p = 49957 then 1000020817921/1000000000000 else
  if p = 51157 then 62501259909/62500000000 else
  if p = 51199 then 62502145841/62500000000 else
  if p = 63949 then 50000904043/50000000000 else
  if p = 79999 then 125001611349/125000000000 else
  if p = 81853 then 100001259881/100000000000 else
  if p = 97549 then 250002819099/250000000000 else
  if p = 102397 then 200002960307/200000000000 else
  if p = 126949 then 1000008123343/1000000000000 else
  if p = 127849 then 1000008066159/1000000000000 else
  if p = 199831 then 250001290153/250000000000 else
  if p = 204793 then 500002517787/500000000000 else
  if p = 319831 then 500001719659/500000000000 else
  if p = 497449 then 1000002211283/1000000000000 else
  if p = 511579 then 125000259613/125000000000 else
  if p = 511591 then 6250015271/6250000000 else
  if p = 511711 then 500001007649/500000000000 else
  if p = 639949 then 500000821941/500000000000 else
  if p = 2046349 then 200000122169/200000000000 else
  if p = 3197449 then 1000000390937/1000000000000 else
  if p = 3999949 then 125000032227/125000000000 else
  if p = 12798979 then 1000000081257/1000000000000 else
  ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxHeartbeats 2000000 in
theorem shape {p : ℕ} (hp : p.Prime) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases special : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨ p = 103 ∨ p = 127 ∨ p = 157 ∨ p = 199 ∨ p = 397 ∨ p = 487 ∨ p = 499 ∨ p = 997 ∨ p = 1249 ∨ p = 1279 ∨ p = 1459 ∨ p = 1951 ∨ p = 1993 ∨ p = 1999 ∨ p = 2539 ∨ p = 2557 ∨ p = 2917 ∨ p = 3049 ∨ p = 4999 ∨ p = 5077 ∨ p = 5113 ∨ p = 5119 ∨ p = 6367 ∨ p = 9949 ∨ p = 12703 ∨ p = 12799 ∨ p = 15583 ∨ p = 15607 ∨ p = 15991 ∨ p = 24979 ∨ p = 25579 ∨ p = 29179 ∨ p = 31981 ∨ p = 39019 ∨ p = 39979 ∨ p = 40927 ∨ p = 46687 ∨ p = 49957 ∨ p = 51157 ∨ p = 51199 ∨ p = 63949 ∨ p = 79999 ∨ p = 81853 ∨ p = 97549 ∨ p = 102397 ∨ p = 126949 ∨ p = 127849 ∨ p = 199831 ∨ p = 204793 ∨ p = 319831 ∨ p = 497449 ∨ p = 511579 ∨ p = 511591 ∨ p = 511711 ∨ p = 639949 ∨ p = 2046349 ∨ p = 3197449 ∨ p = 3999949 ∨ p = 12798979
  · rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · push Not at special
    obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h199, h397, h487, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := special
    simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h199, if_neg h397, if_neg h487, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979]
    exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxHeartbeats 2000000 in
theorem special_of_ne {c : ℕ} (different : weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1)) :
    c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 19 ∨ c = 31 ∨ c = 37 ∨ c = 61 ∨ c = 73 ∨ c = 79 ∨ c = 103 ∨ c = 127 ∨ c = 157 ∨ c = 199 ∨ c = 397 ∨ c = 487 ∨ c = 499 ∨ c = 997 ∨ c = 1249 ∨ c = 1279 ∨ c = 1459 ∨ c = 1951 ∨ c = 1993 ∨ c = 1999 ∨ c = 2539 ∨ c = 2557 ∨ c = 2917 ∨ c = 3049 ∨ c = 4999 ∨ c = 5077 ∨ c = 5113 ∨ c = 5119 ∨ c = 6367 ∨ c = 9949 ∨ c = 12703 ∨ c = 12799 ∨ c = 15583 ∨ c = 15607 ∨ c = 15991 ∨ c = 24979 ∨ c = 25579 ∨ c = 29179 ∨ c = 31981 ∨ c = 39019 ∨ c = 39979 ∨ c = 40927 ∨ c = 46687 ∨ c = 49957 ∨ c = 51157 ∨ c = 51199 ∨ c = 63949 ∨ c = 79999 ∨ c = 81853 ∨ c = 97549 ∨ c = 102397 ∨ c = 126949 ∨ c = 127849 ∨ c = 199831 ∨ c = 204793 ∨ c = 319831 ∨ c = 497449 ∨ c = 511579 ∨ c = 511591 ∨ c = 511711 ∨ c = 639949 ∨ c = 2046349 ∨ c = 3197449 ∨ c = 3999949 ∨ c = 12798979 := by
  by_contra h
  push Not at h
  obtain ⟨h3, h7, h13, h19, h31, h37, h61, h73, h79, h103, h127, h157, h199, h397, h487, h499, h997, h1249, h1279, h1459, h1951, h1993, h1999, h2539, h2557, h2917, h3049, h4999, h5077, h5113, h5119, h6367, h9949, h12703, h12799, h15583, h15607, h15991, h24979, h25579, h29179, h31981, h39019, h39979, h40927, h46687, h49957, h51157, h51199, h63949, h79999, h81853, h97549, h102397, h126949, h127849, h199831, h204793, h319831, h497449, h511579, h511591, h511711, h639949, h2046349, h3197449, h3999949, h12798979⟩ := h
  exact different (by simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h19, if_neg h31, if_neg h37, if_neg h61, if_neg h73, if_neg h79, if_neg h103, if_neg h127, if_neg h157, if_neg h199, if_neg h397, if_neg h487, if_neg h499, if_neg h997, if_neg h1249, if_neg h1279, if_neg h1459, if_neg h1951, if_neg h1993, if_neg h1999, if_neg h2539, if_neg h2557, if_neg h2917, if_neg h3049, if_neg h4999, if_neg h5077, if_neg h5113, if_neg h5119, if_neg h6367, if_neg h9949, if_neg h12703, if_neg h12799, if_neg h15583, if_neg h15607, if_neg h15991, if_neg h24979, if_neg h25579, if_neg h29179, if_neg h31981, if_neg h39019, if_neg h39979, if_neg h40927, if_neg h46687, if_neg h49957, if_neg h51157, if_neg h51199, if_neg h63949, if_neg h79999, if_neg h81853, if_neg h97549, if_neg h102397, if_neg h126949, if_neg h127849, if_neg h199831, if_neg h204793, if_neg h319831, if_neg h497449, if_neg h511579, if_neg h511591, if_neg h511711, if_neg h639949, if_neg h2046349, if_neg h3197449, if_neg h3999949, if_neg h12798979])

theorem adv61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (least : Least 61 p) :
    (1 + 1/((61 : ℕ) : ℚ)) * weight p ≤ weight 61 := by
  rcases Nat.lt_or_ge p 3903 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 61) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 61 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 61) (N := 3903) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (least : Least 73 p) :
    (1 + 1/((73 : ℕ) : ℚ)) * weight p ≤ weight 73 := by
  rcases Nat.lt_or_ge p 4671 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 73) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 73 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 73) (N := 4671) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (least : Least 127 p) :
    (1 + 1/((127 : ℕ) : ℚ)) * weight p ≤ weight 127 := by
  rcases Nat.lt_or_ge p 8127 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 127) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 127 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 127) (N := 8127) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv199 {p : ℕ} (hp : p.Prime) (hd : 199 ∣ p + 1)
    (least : Least 199 p) :
    (1 + 1/((199 : ℕ) : ℚ)) * weight p ≤ weight 199 := by
  rcases Nat.lt_or_ge p 12735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 199) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 199 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 199) (N := 12735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv397 {p : ℕ} (hp : p.Prime) (hd : 397 ∣ p + 1)
    (least : Least 397 p) :
    (1 + 1/((397 : ℕ) : ℚ)) * weight p ≤ weight 397 := by
  rcases Nat.lt_or_ge p 25407 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 397) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 397 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 397) (N := 25407) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv487 {p : ℕ} (hp : p.Prime) (hd : 487 ∣ p + 1)
    (least : Least 487 p) :
    (1 + 1/((487 : ℕ) : ℚ)) * weight p ≤ weight 487 := by
  rcases Nat.lt_or_ge p 31167 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 487) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 487 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 487) (N := 31167) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv499 {p : ℕ} (hp : p.Prime) (hd : 499 ∣ p + 1)
    (least : Least 499 p) :
    (1 + 1/((499 : ℕ) : ℚ)) * weight p ≤ weight 499 := by
  rcases Nat.lt_or_ge p 31935 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 499) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 499 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 499) (N := 31935) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv997 {p : ℕ} (hp : p.Prime) (hd : 997 ∣ p + 1)
    (least : Least 997 p) :
    (1 + 1/((997 : ℕ) : ℚ)) * weight p ≤ weight 997 := by
  rcases Nat.lt_or_ge p 63807 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 997) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 997 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 997) (N := 63807) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1249 {p : ℕ} (hp : p.Prime) (hd : 1249 ∣ p + 1)
    (least : Least 1249 p) :
    (1 + 1/((1249 : ℕ) : ℚ)) * weight p ≤ weight 1249 := by
  rcases Nat.lt_or_ge p 79935 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1249) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1249 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1249) (N := 79935) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1279 {p : ℕ} (hp : p.Prime) (hd : 1279 ∣ p + 1)
    (least : Least 1279 p) :
    (1 + 1/((1279 : ℕ) : ℚ)) * weight p ≤ weight 1279 := by
  rcases Nat.lt_or_ge p 81855 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1279) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1279 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1279) (N := 81855) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1459 {p : ℕ} (hp : p.Prime) (hd : 1459 ∣ p + 1)
    (least : Least 1459 p) :
    (1 + 1/((1459 : ℕ) : ℚ)) * weight p ≤ weight 1459 := by
  rcases Nat.lt_or_ge p 93375 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1459) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1459 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1459) (N := 93375) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1951 {p : ℕ} (hp : p.Prime) (hd : 1951 ∣ p + 1)
    (least : Least 1951 p) :
    (1 + 1/((1951 : ℕ) : ℚ)) * weight p ≤ weight 1951 := by
  rcases Nat.lt_or_ge p 124863 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1951) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1951 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1951) (N := 124863) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1993 {p : ℕ} (hp : p.Prime) (hd : 1993 ∣ p + 1)
    (least : Least 1993 p) :
    (1 + 1/((1993 : ℕ) : ℚ)) * weight p ≤ weight 1993 := by
  rcases Nat.lt_or_ge p 127551 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1993) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1993 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1993) (N := 127551) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv1999 {p : ℕ} (hp : p.Prime) (hd : 1999 ∣ p + 1)
    (least : Least 1999 p) :
    (1 + 1/((1999 : ℕ) : ℚ)) * weight p ≤ weight 1999 := by
  rcases Nat.lt_or_ge p 127935 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 1999) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 1999 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 1999) (N := 127935) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv2539 {p : ℕ} (hp : p.Prime) (hd : 2539 ∣ p + 1)
    (least : Least 2539 p) :
    (1 + 1/((2539 : ℕ) : ℚ)) * weight p ≤ weight 2539 := by
  rcases Nat.lt_or_ge p 162495 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 2539) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 2539 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 2539) (N := 162495) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv2557 {p : ℕ} (hp : p.Prime) (hd : 2557 ∣ p + 1)
    (least : Least 2557 p) :
    (1 + 1/((2557 : ℕ) : ℚ)) * weight p ≤ weight 2557 := by
  rcases Nat.lt_or_ge p 163647 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 2557) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 2557 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 2557) (N := 163647) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv2917 {p : ℕ} (hp : p.Prime) (hd : 2917 ∣ p + 1)
    (least : Least 2917 p) :
    (1 + 1/((2917 : ℕ) : ℚ)) * weight p ≤ weight 2917 := by
  rcases Nat.lt_or_ge p 186687 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 2917) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 2917 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 2917) (N := 186687) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv3049 {p : ℕ} (hp : p.Prime) (hd : 3049 ∣ p + 1)
    (least : Least 3049 p) :
    (1 + 1/((3049 : ℕ) : ℚ)) * weight p ≤ weight 3049 := by
  rcases Nat.lt_or_ge p 195135 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 3049) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 3049 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 3049) (N := 195135) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv4999 {p : ℕ} (hp : p.Prime) (hd : 4999 ∣ p + 1)
    (least : Least 4999 p) :
    (1 + 1/((4999 : ℕ) : ℚ)) * weight p ≤ weight 4999 := by
  rcases Nat.lt_or_ge p 319935 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 4999) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 4999 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 4999) (N := 319935) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv5077 {p : ℕ} (hp : p.Prime) (hd : 5077 ∣ p + 1)
    (least : Least 5077 p) :
    (1 + 1/((5077 : ℕ) : ℚ)) * weight p ≤ weight 5077 := by
  rcases Nat.lt_or_ge p 324927 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 5077) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 5077 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 5077) (N := 324927) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv5113 {p : ℕ} (hp : p.Prime) (hd : 5113 ∣ p + 1)
    (least : Least 5113 p) :
    (1 + 1/((5113 : ℕ) : ℚ)) * weight p ≤ weight 5113 := by
  rcases Nat.lt_or_ge p 327231 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 5113) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 5113 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 5113) (N := 327231) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv5119 {p : ℕ} (hp : p.Prime) (hd : 5119 ∣ p + 1)
    (least : Least 5119 p) :
    (1 + 1/((5119 : ℕ) : ℚ)) * weight p ≤ weight 5119 := by
  rcases Nat.lt_or_ge p 327615 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 5119) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 5119 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 5119) (N := 327615) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv6367 {p : ℕ} (hp : p.Prime) (hd : 6367 ∣ p + 1)
    (least : Least 6367 p) :
    (1 + 1/((6367 : ℕ) : ℚ)) * weight p ≤ weight 6367 := by
  rcases Nat.lt_or_ge p 407487 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 6367) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 6367 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 6367) (N := 407487) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv9949 {p : ℕ} (hp : p.Prime) (hd : 9949 ∣ p + 1)
    (least : Least 9949 p) :
    (1 + 1/((9949 : ℕ) : ℚ)) * weight p ≤ weight 9949 := by
  rcases Nat.lt_or_ge p 636735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 9949) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 9949 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 9949) (N := 636735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv12703 {p : ℕ} (hp : p.Prime) (hd : 12703 ∣ p + 1)
    (least : Least 12703 p) :
    (1 + 1/((12703 : ℕ) : ℚ)) * weight p ≤ weight 12703 := by
  rcases Nat.lt_or_ge p 812991 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 12703) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 12703 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 12703) (N := 812991) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv12799 {p : ℕ} (hp : p.Prime) (hd : 12799 ∣ p + 1)
    (least : Least 12799 p) :
    (1 + 1/((12799 : ℕ) : ℚ)) * weight p ≤ weight 12799 := by
  rcases Nat.lt_or_ge p 819135 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 12799) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 12799 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 12799) (N := 819135) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv15583 {p : ℕ} (hp : p.Prime) (hd : 15583 ∣ p + 1)
    (least : Least 15583 p) :
    (1 + 1/((15583 : ℕ) : ℚ)) * weight p ≤ weight 15583 := by
  rcases Nat.lt_or_ge p 997311 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 15583) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 15583 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 15583) (N := 997311) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv15607 {p : ℕ} (hp : p.Prime) (hd : 15607 ∣ p + 1)
    (least : Least 15607 p) :
    (1 + 1/((15607 : ℕ) : ℚ)) * weight p ≤ weight 15607 := by
  rcases Nat.lt_or_ge p 998847 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 15607) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 15607 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 15607) (N := 998847) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv15991 {p : ℕ} (hp : p.Prime) (hd : 15991 ∣ p + 1)
    (least : Least 15991 p) :
    (1 + 1/((15991 : ℕ) : ℚ)) * weight p ≤ weight 15991 := by
  rcases Nat.lt_or_ge p 1023423 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 15991) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 15991 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 15991) (N := 1023423) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv24979 {p : ℕ} (hp : p.Prime) (hd : 24979 ∣ p + 1)
    (least : Least 24979 p) :
    (1 + 1/((24979 : ℕ) : ℚ)) * weight p ≤ weight 24979 := by
  rcases Nat.lt_or_ge p 1598655 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 24979) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 24979 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 24979) (N := 1598655) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv25579 {p : ℕ} (hp : p.Prime) (hd : 25579 ∣ p + 1)
    (least : Least 25579 p) :
    (1 + 1/((25579 : ℕ) : ℚ)) * weight p ≤ weight 25579 := by
  rcases Nat.lt_or_ge p 1637055 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 25579) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 25579 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 25579) (N := 1637055) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv29179 {p : ℕ} (hp : p.Prime) (hd : 29179 ∣ p + 1)
    (least : Least 29179 p) :
    (1 + 1/((29179 : ℕ) : ℚ)) * weight p ≤ weight 29179 := by
  rcases Nat.lt_or_ge p 1867455 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 29179) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 29179 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 29179) (N := 1867455) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv31981 {p : ℕ} (hp : p.Prime) (hd : 31981 ∣ p + 1)
    (least : Least 31981 p) :
    (1 + 1/((31981 : ℕ) : ℚ)) * weight p ≤ weight 31981 := by
  rcases Nat.lt_or_ge p 2046783 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 31981) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 31981 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 31981) (N := 2046783) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv39019 {p : ℕ} (hp : p.Prime) (hd : 39019 ∣ p + 1)
    (least : Least 39019 p) :
    (1 + 1/((39019 : ℕ) : ℚ)) * weight p ≤ weight 39019 := by
  rcases Nat.lt_or_ge p 2497215 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 39019) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 39019 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 39019) (N := 2497215) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv39979 {p : ℕ} (hp : p.Prime) (hd : 39979 ∣ p + 1)
    (least : Least 39979 p) :
    (1 + 1/((39979 : ℕ) : ℚ)) * weight p ≤ weight 39979 := by
  rcases Nat.lt_or_ge p 2558655 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 39979) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 39979 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 39979) (N := 2558655) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv40927 {p : ℕ} (hp : p.Prime) (hd : 40927 ∣ p + 1)
    (least : Least 40927 p) :
    (1 + 1/((40927 : ℕ) : ℚ)) * weight p ≤ weight 40927 := by
  rcases Nat.lt_or_ge p 2619327 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 40927) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 40927 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 40927) (N := 2619327) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv46687 {p : ℕ} (hp : p.Prime) (hd : 46687 ∣ p + 1)
    (least : Least 46687 p) :
    (1 + 1/((46687 : ℕ) : ℚ)) * weight p ≤ weight 46687 := by
  rcases Nat.lt_or_ge p 2987967 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 46687) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 46687 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 46687) (N := 2987967) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv49957 {p : ℕ} (hp : p.Prime) (hd : 49957 ∣ p + 1)
    (least : Least 49957 p) :
    (1 + 1/((49957 : ℕ) : ℚ)) * weight p ≤ weight 49957 := by
  rcases Nat.lt_or_ge p 3197247 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 49957) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 49957 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 49957) (N := 3197247) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv51157 {p : ℕ} (hp : p.Prime) (hd : 51157 ∣ p + 1)
    (least : Least 51157 p) :
    (1 + 1/((51157 : ℕ) : ℚ)) * weight p ≤ weight 51157 := by
  rcases Nat.lt_or_ge p 3274047 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 51157) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 51157 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 51157) (N := 3274047) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv51199 {p : ℕ} (hp : p.Prime) (hd : 51199 ∣ p + 1)
    (least : Least 51199 p) :
    (1 + 1/((51199 : ℕ) : ℚ)) * weight p ≤ weight 51199 := by
  rcases Nat.lt_or_ge p 3276735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 51199) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 51199 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 51199) (N := 3276735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv63949 {p : ℕ} (hp : p.Prime) (hd : 63949 ∣ p + 1)
    (least : Least 63949 p) :
    (1 + 1/((63949 : ℕ) : ℚ)) * weight p ≤ weight 63949 := by
  rcases Nat.lt_or_ge p 4092735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 63949) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 63949 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 63949) (N := 4092735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv79999 {p : ℕ} (hp : p.Prime) (hd : 79999 ∣ p + 1)
    (least : Least 79999 p) :
    (1 + 1/((79999 : ℕ) : ℚ)) * weight p ≤ weight 79999 := by
  rcases Nat.lt_or_ge p 5119935 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 79999) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 79999 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 79999) (N := 5119935) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv81853 {p : ℕ} (hp : p.Prime) (hd : 81853 ∣ p + 1)
    (least : Least 81853 p) :
    (1 + 1/((81853 : ℕ) : ℚ)) * weight p ≤ weight 81853 := by
  rcases Nat.lt_or_ge p 5238591 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 81853) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 81853 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 81853) (N := 5238591) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv97549 {p : ℕ} (hp : p.Prime) (hd : 97549 ∣ p + 1)
    (least : Least 97549 p) :
    (1 + 1/((97549 : ℕ) : ℚ)) * weight p ≤ weight 97549 := by
  rcases Nat.lt_or_ge p 6243135 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 97549) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 97549 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 97549) (N := 6243135) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv102397 {p : ℕ} (hp : p.Prime) (hd : 102397 ∣ p + 1)
    (least : Least 102397 p) :
    (1 + 1/((102397 : ℕ) : ℚ)) * weight p ≤ weight 102397 := by
  rcases Nat.lt_or_ge p 6553407 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 102397) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 102397 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 102397) (N := 6553407) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv126949 {p : ℕ} (hp : p.Prime) (hd : 126949 ∣ p + 1)
    (least : Least 126949 p) :
    (1 + 1/((126949 : ℕ) : ℚ)) * weight p ≤ weight 126949 := by
  rcases Nat.lt_or_ge p 8124735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 126949) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 126949 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 126949) (N := 8124735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv127849 {p : ℕ} (hp : p.Prime) (hd : 127849 ∣ p + 1)
    (least : Least 127849 p) :
    (1 + 1/((127849 : ℕ) : ℚ)) * weight p ≤ weight 127849 := by
  rcases Nat.lt_or_ge p 8182335 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 127849) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 127849 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 127849) (N := 8182335) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv199831 {p : ℕ} (hp : p.Prime) (hd : 199831 ∣ p + 1)
    (least : Least 199831 p) :
    (1 + 1/((199831 : ℕ) : ℚ)) * weight p ≤ weight 199831 := by
  rcases Nat.lt_or_ge p 12789183 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 199831) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 199831 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 199831) (N := 12789183) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv204793 {p : ℕ} (hp : p.Prime) (hd : 204793 ∣ p + 1)
    (least : Least 204793 p) :
    (1 + 1/((204793 : ℕ) : ℚ)) * weight p ≤ weight 204793 := by
  rcases Nat.lt_or_ge p 13106751 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 204793) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 204793 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 204793) (N := 13106751) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv319831 {p : ℕ} (hp : p.Prime) (hd : 319831 ∣ p + 1)
    (least : Least 319831 p) :
    (1 + 1/((319831 : ℕ) : ℚ)) * weight p ≤ weight 319831 := by
  rcases Nat.lt_or_ge p 20469183 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 319831) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 319831 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 319831) (N := 20469183) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv497449 {p : ℕ} (hp : p.Prime) (hd : 497449 ∣ p + 1)
    (least : Least 497449 p) :
    (1 + 1/((497449 : ℕ) : ℚ)) * weight p ≤ weight 497449 := by
  rcases Nat.lt_or_ge p 31836735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 497449) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 497449 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 497449) (N := 31836735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv511579 {p : ℕ} (hp : p.Prime) (hd : 511579 ∣ p + 1)
    (least : Least 511579 p) :
    (1 + 1/((511579 : ℕ) : ℚ)) * weight p ≤ weight 511579 := by
  rcases Nat.lt_or_ge p 32741055 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 511579) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 511579 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 511579) (N := 32741055) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv511591 {p : ℕ} (hp : p.Prime) (hd : 511591 ∣ p + 1)
    (least : Least 511591 p) :
    (1 + 1/((511591 : ℕ) : ℚ)) * weight p ≤ weight 511591 := by
  rcases Nat.lt_or_ge p 32741823 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 511591) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 511591 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 511591) (N := 32741823) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv511711 {p : ℕ} (hp : p.Prime) (hd : 511711 ∣ p + 1)
    (least : Least 511711 p) :
    (1 + 1/((511711 : ℕ) : ℚ)) * weight p ≤ weight 511711 := by
  rcases Nat.lt_or_ge p 32749503 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 511711) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 511711 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 511711) (N := 32749503) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv639949 {p : ℕ} (hp : p.Prime) (hd : 639949 ∣ p + 1)
    (least : Least 639949 p) :
    (1 + 1/((639949 : ℕ) : ℚ)) * weight p ≤ weight 639949 := by
  rcases Nat.lt_or_ge p 40956735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 639949) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 639949 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 639949) (N := 40956735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv2046349 {p : ℕ} (hp : p.Prime) (hd : 2046349 ∣ p + 1)
    (least : Least 2046349 p) :
    (1 + 1/((2046349 : ℕ) : ℚ)) * weight p ≤ weight 2046349 := by
  rcases Nat.lt_or_ge p 130966335 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 2046349) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 2046349 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 2046349) (N := 130966335) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv3197449 {p : ℕ} (hp : p.Prime) (hd : 3197449 ∣ p + 1)
    (least : Least 3197449 p) :
    (1 + 1/((3197449 : ℕ) : ℚ)) * weight p ≤ weight 3197449 := by
  rcases Nat.lt_or_ge p 204636735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 3197449) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 3197449 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 3197449) (N := 204636735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv3999949 {p : ℕ} (hp : p.Prime) (hd : 3999949 ∣ p + 1)
    (least : Least 3999949 p) :
    (1 + 1/((3999949 : ℕ) : ℚ)) * weight p ≤ weight 3999949 := by
  rcases Nat.lt_or_ge p 255996735 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 3999949) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 3999949 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 3999949) (N := 255996735) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem adv12798979 {p : ℕ} (hp : p.Prime) (hd : 12798979 ∣ p + 1)
    (least : Least 12798979 p) :
    (1 + 1/((12798979 : ℕ) : ℚ)) * weight p ≤ weight 12798979 := by
  rcases Nat.lt_or_ge p 819134655 with hlt | far
  · obtain ⟨k, hk, hpk⟩ := kform (c := 12798979) (by norm_num) (by norm_num) hp hd least (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk
    all_goals
      have e : p = 12798979 * k - 1 := by omega
      rw [hk] at e
      norm_num at e
      rw [e] at hp ⊢
      (try norm_num at hp) <;> norm_num [weight]
  · exact far_step (c := 12798979) (N := 819134655) (by norm_num) far (shape hp).2 (by norm_num [weight])

theorem advance {P : Finset ℕ} {p c : ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : Least c p)
    (different : weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1))
    (present : p ∈ P) (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → 5023 ≤ v) :
    (1 + 1/(c : ℚ)) * weight p ≤ weight c := by
  have upper := (shape hp).2
  rcases special_of_ne different with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 hd).elim
  · rcases nx7_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=7) (N:=97) (by norm_num) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by norm_num) (by norm_num) (by decide) h
      omega
    rcases nx13_no37 hp hd h3 no7 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=13) (N:=337) (by norm_num) far upper (by norm_num [weight])
  · rcases nx19_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=19) (N:=151) (by norm_num) far upper (by norm_num [weight])
  · rcases nx31_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=31) (N:=433) (by norm_num) far upper (by norm_num [weight])
  · rcases nx37_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=37) (N:=739) (by norm_num) far upper (by norm_num [weight])
  · exact adv61 hp hd least
  · exact adv73 hp hd least
  · rcases nx79_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=79) (N:=631) (by norm_num) far upper (by norm_num [weight])
  · exact far_step (c:=103) (N:=11329) (by norm_num) (h103 p present hd) upper (by norm_num [weight])
  · exact adv127 hp hd least
  · exact far_step (c:=157) (N:=5023) (by norm_num) (h157 p present hd) upper (by norm_num [weight])
  · exact adv199 hp hd least
  · exact adv397 hp hd least
  · exact adv487 hp hd least
  · exact adv499 hp hd least
  · exact adv997 hp hd least
  · exact adv1249 hp hd least
  · exact adv1279 hp hd least
  · exact adv1459 hp hd least
  · exact adv1951 hp hd least
  · exact adv1993 hp hd least
  · exact adv1999 hp hd least
  · exact adv2539 hp hd least
  · exact adv2557 hp hd least
  · exact adv2917 hp hd least
  · exact adv3049 hp hd least
  · exact adv4999 hp hd least
  · exact adv5077 hp hd least
  · exact adv5113 hp hd least
  · exact adv5119 hp hd least
  · exact adv6367 hp hd least
  · exact adv9949 hp hd least
  · exact adv12703 hp hd least
  · exact adv12799 hp hd least
  · exact adv15583 hp hd least
  · exact adv15607 hp hd least
  · exact adv15991 hp hd least
  · exact adv24979 hp hd least
  · exact adv25579 hp hd least
  · exact adv29179 hp hd least
  · exact adv31981 hp hd least
  · exact adv39019 hp hd least
  · exact adv39979 hp hd least
  · exact adv40927 hp hd least
  · exact adv46687 hp hd least
  · exact adv49957 hp hd least
  · exact adv51157 hp hd least
  · exact adv51199 hp hd least
  · exact adv63949 hp hd least
  · exact adv79999 hp hd least
  · exact adv81853 hp hd least
  · exact adv97549 hp hd least
  · exact adv102397 hp hd least
  · exact adv126949 hp hd least
  · exact adv127849 hp hd least
  · exact adv199831 hp hd least
  · exact adv204793 hp hd least
  · exact adv319831 hp hd least
  · exact adv497449 hp hd least
  · exact adv511579 hp hd least
  · exact adv511591 hp hd least
  · exact adv511711 hp hd least
  · exact adv639949 hp hd least
  · exact adv2046349 hp hd least
  · exact adv3197449 hp hd least
  · exact adv3999949 hp hd least
  · exact adv12798979 hp hd least

theorem impossible {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h103 : ∀ v ∈ P, 103 ∣ v+1 → 11329 ≤ v)
    (h157 : ∀ v ∈ P, 157 ∣ v+1 → 5023 ≤ v) : False := by
  have hK0 : 0 < 5 ^ e := by positivity
  have hKK : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) ≤ 1 + 1 / (5 : ℚ) ^ 20 := by
    have hle : (5 : ℚ) ^ 20 ≤ (5 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : 1 / (5 : ℚ) ^ e ≤ 1 / (5 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) hle
    have hsplit : (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) = 1 + 1 / (5 : ℚ) ^ e := by
      push_cast; field_simp; ring
    linarith
  classical
  obtain ⟨L,hLP,leaf,main⟩ := master_gen hP (hK5 e) hK0 E weight
    (fun p hp => shape (hP p hp).1)
    (fun p hp c _ hd least different => advance (hP p hp).1 hd (h3cl p hp)
      least different hp h103 h157)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5 :=
    fun q hq c prime n2 dvd => Finset.mem_singleton.mp (leaf q hq c prime n2 dvd)
  have pos (p : ℕ) (hp : p ∈ P) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (shape (hP p hp).1).1
  have hm := mersenne_bound weight (L.filter (fun q => ¬5 ∣ q+1))
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => by
      obtain ⟨hL, hn⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (hleaf5 q hL c hc h2 hd ▸ hd)))
    (fun q hq => ⟨pos q (hLP (Finset.mem_filter.mp hq).1),
      (shape (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩) (by norm_num [weight])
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
  have hW : ∀ q ∈ leafSet, 1 ≤ weight q := by
    intro q hq
    simp only [leafSet, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [weight]
  have hz := five_leaves (S:=S) (β:=weight)
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform hW
  have hprodW : (0:ℚ) ≤ ∏ q ∈ leafSet, weight q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one (hW q hq))
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by norm_num [weight])
  have product : (∏ q ∈ L, weight q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), weight q) *
      ∏ q ∈ S, weight q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) weight, mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (5 : ℚ) ^ 20) *
      ((weight 3 * weight 7 * weight 31 * weight 127) * (2048 / 2047) *
        ((∏ q ∈ leafSet, weight q) * tailFactor)) < 2 := by
    norm_num [weight, tailFactor, leafSet, Finset.prod_insert]
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (mul_nonneg (by norm_num [weight]) (mul_nonneg hprodW (by norm_num [tailFactor]))) hnum

end ChainDepth

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H4 := by
  refine ⟨19, ?_⟩
  intro n h hiff he283 heodd _ _ _ _ _ _ _ _ _ P hsup
  obtain ⟨p, hpP, r, hrP, h103p, h157r, u103, u157, _, hp32, hr50⟩ := hsup
  by_contra! large
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  obtain ⟨hP, _, E⟩ := setup h hiff
  obtain ⟨-, -, -, -, -, -, -, S8⟩ := facts hP (hK5 (n.factorization 5)) E
  have h3K : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (e := n.factorization 5)
        (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  have h3cl := S8 3 (by norm_num) (by norm_num) (by decide) h3K
  exact ChainDepth.impossible he283 hm20 hP E h3cl
    (fun v hv hd => by rw [u103 v hv hd]; exact hp32)
    (fun v hv hd => by rw [u157 v hv hd]; exact hr50)
