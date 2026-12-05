import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-!
For a sole repeated factor 5 with odd exponent above 283, decomposing the
prime-successor forest bounds the abundance by the product on its leaves.
We enumerate all prime leaves of the form 2^k 5^j - 1 for k ≤ 11 and j ≤ 4.
Four geometric tails cover larger k, and a fifth covers all larger j.
When 103 is absent, the first possible successor of 13 is at least 571.

The forest argument, the Mersenne estimates, and the separate row and box
telescoping lemmas are due to @DPS0340 in the canonical parent. The rectangle
estimate and the strict final bound close this leaf.
-/

namespace FiveWithout103
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def tailFactor : ℚ :=
  (1280/1278)*(5120/5118)*(12800/12798)*(51200/51198)*(500/498)*(2000/1998)*
  (1250/1248)*(5000/4998)*(80000/79998)*
  (10240/10238)*(51200/51198)*(256000/255998)*(1280000/1279998)*(3125/3122)

/-- Count the possible prime leaves in the rectangle 1 ≤ k ≤ 11, 1 ≤ j ≤ 4
and telescope the complement separately in each row. -/
private theorem five_leaves {S : Finset ℕ} {β : ℕ → ℚ} {w19 w79 b199 : ℚ}
    (pr : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*5^j)
    (at19 : 19 ∈ S → β 19 = w19) (at79 : 79 ∈ S → β 79 = w79)
    (at199 : 199 ∈ S → β 199 = b199)
    (one19 : 1 ≤ w19) (one79 : 1 ≤ w79) (one199 : 1 ≤ b199) :
    ∏ q ∈ S, β q ≤ w19*w79*b199*tailFactor := by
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
  let W : Finset ℕ := {19,79,199,1279,5119,12799,51199,499,1999,1249,4999,79999}
  have cells : ∀ a : Fin 12, ∀ b : Fin 5, 1 ≤ a.val → 1 ≤ b.val →
      let t := 2^a.val*5^b.val-1
      t ∈ W ∨ ∃ d : Fin 32, 1 < d.val ∧ d.val < t ∧ d.val ∣ t := by decide +kernel
  have sub : A ⊆ W := by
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
  let g : ℕ → ℚ := fun q => if q=19 then w19 else if q=79 then w79 else if q=199 then b199
    else ((q:ℚ)+1)/((q:ℚ)-1)
  have gOne : ∀ q ∈ W, 1 ≤ g q := by
    intro q hq
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [g] <;> assumption
  have boundA : ∏ q ∈ A, β q ≤ w19*w79*b199*(1280/1278)*(5120/5118)*
      (12800/12798)*(51200/51198)*(500/498)*(2000/1998)*(1250/1248)*(5000/4998)*(80000/79998) := by
    calc
      _ ≤ ∏ q ∈ A, g q := Finset.prod_le_prod (fun q hq => (hβ q (inA hq)).1) (fun q hq => by
        by_cases e19 : q=19
        · subst q; simpa [g] using (at19 (inA hq)).le
        by_cases e79 : q=79
        · subst q; simpa [g] using (at79 (inA hq)).le
        by_cases e199 : q=199
        · subst q; simpa [g] using (at199 (inA hq)).le
        simpa [g,e19,e79,e199] using (hβ q (inA hq)).2)
      _ ≤ ∏ q ∈ W, g q := prod_subset_one_le sub (fun q hq => le_trans (by norm_num) (gOne q (sub hq))) gOne
      _ = _ := by norm_num [W,g,Finset.prod_insert] <;> ring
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
  have w19nonneg : 0 ≤ w19 := by linarith
  have w79nonneg : 0 ≤ w79 := by linarith
  have b199nonneg : 0 ≤ b199 := by linarith
  have hAB := mul_le_mul boundA boundB hB0 (by positivity)
  have hABC := mul_le_mul hAB boundC hC0 (by positivity)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => j q ≤ 4) β,
      ← Finset.prod_filter_mul_prod_filter_not T (fun q => k q ≤ 11) β]
  exact hABC.trans_eq (by dsimp [tailFactor]; ring)

private theorem next13 {p : ℕ} (prime : p.Prime) (d : 13 ∣ p+1)
    (no3 : ¬3 ∣ p+1) (no7 : ¬7 ∣ p+1) (noSquare : ¬169 ∣ p+1) (miss : p ≠ 103) : 571 ≤ p := by
  by_contra! small
  have table : ∀ q : Fin 571, 13 ∣ q.val+1 → ¬3 ∣ q.val+1 → ¬7 ∣ q.val+1 →
      ¬169 ∣ q.val+1 → q.val ≠ 103 → ¬q.val.Prime := by decide +kernel
  exact table ⟨p,small⟩ d no3 no7 noSquare miss prime

/-- The charge at each exceptional prime pays its own abundance factor and its
largest permitted successor. All other primes use the geometric bound. -/
private def weight (p : ℕ) : ℚ :=
  if p = 3 then 4/3 else
  if p = 7 then (8/7)*((14/13)*(572/570)) else
  if p = 13 then (14/13)*(572/570) else
  if p = 31 then (32/31)*((62/61)*((488/487)*(9740/9738))) else
  if p = 61 then (62/61)*((488/487)*(9740/9738)) else
  if p = 487 then (488/487)*(9740/9738) else
  if p = 127 then (128/127)*(1778/1776) else
  if p = 19 then (20/19)*((38/37)*((74/73)*(1460/1458))) else
  if p = 37 then (38/37)*((74/73)*(1460/1458)) else
  if p = 73 then (74/73)*(1460/1458) else
  if p = 79 then (80/79)*((158/157)*((314/313)*(2504/2502))) else
  if p = 157 then (158/157)*((314/313)*(2504/2502)) else
  if p = 313 then (314/313)*(2504/2502) else
  if p = 199 then (200/199)*((398/397)*(5558/5556)) else
  if p = 397 then (398/397)*(5558/5556) else
  ((p : ℚ)+1)/((p : ℚ)-1)

private theorem shape {p : ℕ} (hp : p.Prime) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases special : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 79 ∨ p = 157 ∨ p = 313 ∨ p = 199 ∨ p = 397
  · rcases special with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · push Not at special
    obtain ⟨h3, h7, h13, h31, h61, h487, h127, h19, h37, h73, h79, h157, h313, h199, h397⟩ := special
    simp only [weight, if_neg h3, if_neg h7, if_neg h13, if_neg h31, if_neg h61, if_neg h487, if_neg h127, if_neg h19, if_neg h37, if_neg h73, if_neg h79, if_neg h157, if_neg h313, if_neg h199, if_neg h397]
    exact ⟨one_add_le_B hp.two_le, le_rfl⟩

private theorem advance {P : Finset ℕ} {p c : ℕ}
    (hp : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1)
    (least : ∀ f : ℕ, f.Prime → f ≠ 2 → f ∉ ({5}:Finset ℕ) → f ∣ p+1 → c ≤ f)
    (different : weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1))
    (present : p ∈ P) (absent : 103 ∉ P) (square : ¬169 ∣ p+1) :
    (1 + 1/(c : ℚ)) * weight p ≤ weight c := by
  have upper := (shape hp).2
  have small : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 79 ∨ c = 157 ∨ c = 313 ∨ c = 199 ∨ c = 397 := by
    by_contra h
    push Not at h
    obtain ⟨n3, n7, n13, n31, n61, n487, n127, n19, n37, n73, n79, n157, n313, n199, n397⟩ := h
    exact different (by simp only [weight, if_neg n3, if_neg n7, if_neg n13, if_neg n31, if_neg n61, if_neg n487, if_neg n127, if_neg n19, if_neg n37, if_neg n73, if_neg n79, if_neg n157, if_neg n313, if_neg n199, if_neg n397])
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h3 hd).elim
  · rcases nx7_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=7) (N:=97) (by decide) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by decide) (by decide) (by decide) h
      omega
    have far := next13 hp hd h3 no7 square (fun eq => absent (eq ▸ present))
    exact far_step (c:=13) (N:=571) (by decide) far upper (by norm_num [weight])
  · rcases nx31_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=31) (N:=433) (by decide) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by decide) (by decide) (by decide) h
      omega
    rcases nx61_no37 hp hd h3 no7 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=61) (N:=1219) (by decide) far upper (by norm_num [weight])
  · have far := nx487_no3 hp hd h3
    exact far_step (c:=487) (N:=9739) (by decide) far upper (by norm_num [weight])
  · have far := nx127_no3 hp hd h3
    exact far_step (c:=127) (N:=1777) (by decide) far upper (by norm_num [weight])
  · rcases nx19_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=19) (N:=151) (by decide) far upper (by norm_num [weight])
  · rcases nx37_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=37) (N:=739) (by decide) far upper (by norm_num [weight])
  · have no7 : ¬7 ∣ p+1 := fun h => by
      have hle := least 7 (by decide) (by decide) (by decide) h
      omega
    have far := nx73_no37 hp hd h3 no7
    exact far_step (c:=73) (N:=1459) (by decide) far upper (by norm_num [weight])
  · rcases nx79_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=79) (N:=631) (by decide) far upper (by norm_num [weight])
  · rcases nx157_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=157) (N:=2511) (by decide) far upper (by norm_num [weight])
  · have far := nx313_no3 hp hd h3
    exact far_step (c:=313) (N:=2503) (by decide) far upper (by norm_num [weight])
  · rcases nx199_no3 hp hd h3 with eq | far
    · subst p; norm_num [weight]
    · exact far_step (c:=199) (N:=6367) (by decide) far upper (by norm_num [weight])
  · have far := nx397_no3 hp hd h3
    exact far_step (c:=397) (N:=5557) (by decide) far upper (by norm_num [weight])

private theorem impossible {m e : ℕ} {P : Finset ℕ} (he283 : 283 < e) (hm20 : 20 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (h169cl : ∀ p ∈ P, ¬169 ∣ p+1) (miss : 103 ∉ P) : False := by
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
      least different hp miss (h169cl p hp))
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
  have hz := five_leaves (S:=S) (β:=weight) (w19:=weight 19) (w79:=weight 79) (b199:=weight 199)
    (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(pos q (hLP (Finset.mem_filter.mp hq).1)).le,
      (shape (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
    hSform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by norm_num [weight]) (by norm_num [weight]) (by norm_num [weight])
  have bound := mul_le_mul hm hz
    (Finset.prod_nonneg (fun q (hq : q ∈ S) => (pos q (hLP (Finset.mem_filter.mp hq).1)).le))
    (by norm_num [weight])
  have product : (∏ q ∈ L, weight q) = (∏ q ∈ L.filter (fun q => ¬5 ∣ q+1), weight q) *
      ∏ q ∈ S, weight q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q+1) weight, mul_comm]
  rw [← product] at bound
  have nonneg := Finset.prod_nonneg (fun q (hq : q ∈ L) => (pos q (hLP hq)).le)
  have base := main.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK (by positivity)) nonneg)
  exact close_20 hm20 (base.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
    (by norm_num) (by norm_num [weight,tailFactor]) (by norm_num [weight,tailFactor])

end FiveWithout103

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2.H3 := by
  refine ⟨19, fun n h hiff he283 heodd _ _ _ _ _ hm _ => ?_⟩
  by_contra! large
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  set a := padicValNat 2 n
  set e := n.factorization 5
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, _, E⟩ := setup h hiff
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨-, -, -, -, -, S6, -, S8⟩ := facts hP (hK5 e) E
  have h3K : 3 ∣ 1 + 5 ^ e :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1) (e := e) (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  have h3cl : ∀ p ∈ P, ¬ 3 ∣ p + 1 := S8 3 (by norm_num) (by norm_num) (by decide) h3K
  exact FiveWithout103.impossible he283 hm20 hP E h3cl (S6 13 (by decide) (by decide) (by decide)) (fun hq => hm (hPn 103 hq))
