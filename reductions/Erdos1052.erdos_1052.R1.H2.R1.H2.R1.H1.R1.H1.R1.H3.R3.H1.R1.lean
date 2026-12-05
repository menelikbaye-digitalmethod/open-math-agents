import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3

-- uses note #240772
-- uses note #243053

/-!
# Two high dyadic indices in the direct-seed branch of Erdős 1052

In the direct-seed case of @RubberDuckDebug316's #41552, the exponent a of
2 cannot equal 512 times an odd number. If a=1024u with u odd, then 12289
belongs to the repeated-prime kernel and u is 3 modulo 6.

The candidate table follows @596050's note #243053 and the index-nine
product estimate of @thematthewdunlop-cpu's note #240772. We include the
full cutoff at 280000 and both certificates. The ten-prime bound uses
@drdedge's #43421 and the path estimate from @sanchan's #24494, as in
#53936. All physical hypotheses are explicit in physical_high_indices.
-/

/- Ten-prime bound for the direct-seed branch of Erdős 1052. The empty-set estimate follows @drdedge (#43421) and the 131071 path refinement follows @sanchan (#24494). The cardinality argument is the one in #53936. -/
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @drdedge

/- For the 223, 991, 1783 branch with 65537 repeated, bound the
number of repeated odd prime factors using the admissibility product and the
Graham path bounds. The case split is whether 8191 divides the number exactly
once. The dyadic exponent itself remains to be bounded in the two new steps.

The path construction and the two node estimates adapt Erdos1052C11 and
Erdos1052C16 from the common ancestor. The Mersenne tail through exponent 19
adapts Erdos1052C19 from the neighboring reduction. The new estimates use a
discount for primes congruent to two modulo three, the gap below a parent of
19, and the absence of the 8191 leaf when that prime is not simple. -/

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C11 Erdos1052C16

/-- The cardinality in the kernel product bounds its whole Euler product. -/
lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

/-- Smooth weights over the full Euler product, allowing a discount for
any selected kernel primes congruent to two modulo three. -/
lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (bad : ∀ z ∈ B, z%3 = 2) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - 2/(3*(z:ℚ)-2)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := by
    have hu : (2622:ℚ) ≤ u := by exact_mod_cast big h
    dsimp [w]; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    norm_num [c,w] at est ⊢; exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,bad z hz,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

end KernelRestriction

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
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
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_refined {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem large_parent19 {p L : ℕ} (lim : L ≤ 7000) (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 1783 ∨ L ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 38*L-1 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 13 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 13 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 1783 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 19 * 1783 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

lemma parent19_of_kernel_gap {P N : Finset ℕ} {m K K' L:ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (hK : ∀ c:ℕ,c.Prime → c ∣ K → c ∈ N)
    (E: (2^m+1)*K'*(∏p ∈ P,(p+1)) = 2^(m+1)*K*∏p ∈ P,p)
    (hNb: ∀z ∈ N,2100 ≤ z) (ker:∀z ∈ N,L ≤ z) (below:1899 ≤ L) (lim:L ≤ 7000)
    (raw:∀ q ∈ P,q<1899 → q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3:∀ p ∈ P,3 ∣ p+1 → p = 5) (T5:∀ p ∈ P,5 ∣ p+1 → p = 19)
    (T7:∀ p ∈ P,7 ∣ p+1 → p = 223) (T31:∀ p ∈ P,31 ∣ p+1 → p = 991)
    (T223:∀ p ∈ P,223 ∣ p+1 → p = 1783) (T991:∀ p ∈ P,991 ∣ p+1 → p = 7927) :
    ∀p ∈ P,19 ∣ p+1 → 38*L-1 ≤ p := by
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts hP hK E
  let core : Finset ℕ := {3,5,7,19,31,223,991,1783}
  have parents {p r : ℕ} (hp:p ∈ P) (hc:r ∈ core) (div:r ∣ p+1)
      (nc:p ∉ core) (away:p ≠ 7927) : r = 19 ∨ r = 1783 := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (nc (by rw [T3 p hp div]; decide)).elim
    · exact (nc (by rw [T5 p hp div]; decide)).elim
    · exact (nc (by rw [T7 p hp div]; decide)).elim
    · exact Or.inl rfl
    · exact (nc (by rw [T31 p hp div]; decide)).elim
    · exact (nc (by rw [T223 p hp div]; decide)).elim
    · exact (away (T991 p hp div)).elim
    · exact Or.inr rfl
  have bound {p} (hp:p ∈ P) (d:19 ∣ p+1) (big:1899 ≤ p) := large_parent19 lim (hP p hp).1 d
    (sq 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp) (h152:=by omega) (h607:=by omega)
  have gap (q : ℕ) : q ∈ P → q<L → q ∈ core := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hp small
      by_contra nc
      have big : 1899 ≤ q := by by_contra! lt; exact nc (raw q hp lt)
      have only (r : ℕ) (rp:r.Prime) (rn:r ≠ 2) (d:r ∣ q+1) : r = 19 ∨ r = 1783 := by
        have twice := two_mul_le rp rn (hP q hp).1 (hP q hp).2 d
        have rN : r ∉ N := fun h => by have := ker r h; omega
        exact parents hp (ih r (by omega) (closed r rp rn rN q hp d) (by omega)) d nc (by omega)
      by_cases d19 : 19 ∣ q+1
      · have t := bound hp d19 big (fun r rp rn d => (only r rp rn d).elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      by_cases d1783 : 1783 ∣ q+1
      · obtain ⟨j,hj⟩ := d1783
        have x : q = 3565 ∨ q = 5348 := by omega
        have prime := (hP q hp).1
        rcases x with rfl|rfl <;> norm_num at prime
      have noOdd (r : ℕ) (rp : r.Prime) (rn : r ≠ 2) (d : r ∣ q+1) : False := by
        rcases only r rp rn d with rfl|rfl
        · exact d19 d
        · exact d1783 d
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with ⟨k,hk⟩ | ⟨r,rp,dr,odd⟩
      swap
      · exact noOdd r rp (by rintro rfl; exact absurd odd (by decide)) dr
      have := mersenne_small7 (hP q hp).1 hk (by omega)
      omega
  intro p hp d
  have nc : p ∉ core := by
    intro hc
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at d
  have big :1899 ≤ p := by by_contra! small; exact nc (raw p hp small)
  apply bound hp d big
  intro r rp rn dr
  by_cases ge : L ≤ r
  · exact Or.inr (Or.inr ge)
  have rN : r ∉ N := fun h => ge (ker r h)
  have away : p ≠ 7927 := by rintro rfl; norm_num at d
  exact (parents hp (gap r (closed r rp rn rN p hp dr) (by omega)) dr nc away).elim Or.inl (fun h => Or.inr (Or.inl h))

lemma relaxed7927 {p : ℕ} (hp:p.Prime) (hd:7927 ∣ p+1) (sq:¬7927*7927 ∣ p+1)
    (other:∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1014655 ≤ p := by
  by_contra! small
  apply (not_le.mpr small)
  apply T7927w hp hd sq
  intro r hr r2 dr
  by_contra! lt
  have co := (Nat.coprime_primes hr (by norm_num : Nat.Prime 7927)).mpr (show r ≠ 7927 by omega)
  have both := Nat.le_of_dvd (by positivity : 0<p+1) (co.mul_dvd_of_dvd_of_dvd dr hd)
  have := other r hr r2 dr
  omega

theorem obstruct_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 239 else 424)/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

theorem obstruct_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 2622 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 176 else 164) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end KernelRestriction

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem kernel_min_card {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 2101 * N.card + 6299 ≤ 4*z := by
  intro z hz
  have hNq : ∀ w ∈ N, (N.card : ℚ) + 3 ≤ w := fun w hw => by exact_mod_cast (hN w hw).2.2
  have h1 : ∀ w ∈ N, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ)) := fun w hw => by
    have := hNq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) ≤
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun w : ℕ =>
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact le_trans zero_le_one (h1 w hz))
      (fun w hw _ => h1 w hw)
    rwa [Finset.prod_singleton] at this
  have hc1 : (1 : ℚ) ≤ (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzq := hNq z hz
  have h2 := hle.trans hΛ
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : 2101*(N.card : ℚ)+6299 ≤ 4*z := by linarith
  exact_mod_cast h3


/- Every admissible support forces a lower bound on its discounted smooth sum. -/
set_option maxHeartbeats 1000000 in
theorem necessary {n : ℕ} {S B : Finset ℕ} {L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2 ≤ S.card) (opts : L = 2622 ∨ L = 7000) (ker : ∀r ∈ S,L ≤ r)
    (incl : B ⊆ S) (bad : ∀r ∈ B,r%3 = 2) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)-(∑z ∈ B,(c/z-2/(3*(z:ℚ)-2)))
    (if 7927 ∣ n ∧ ¬7927^2 ∣ n then
        (if 8191 ∣ n ∧ ¬8191^2 ∣ n then (if L = 7000 then 176 else 164) else (if L = 7000 then 361 else 349))
      else if 8191 ∣ n ∧ ¬8191^2 ∣ n then 239 else 424)/1000000 < rate := by
  intro c rate
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  simp only [←inP 7927 (by norm_num) (by decide),←inP 8191 (by norm_num) (by decide)]
  by_contra! cap
  have lt : rate<1 := by split_ifs at cap <;> linarith
  have hD := discounted_sum (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by have b := ker z hz; clear * - opts b; omega⟩) incl bad
  by_cases m : 7927 ∈ P
  · rw [if_pos m] at cap
    exact obstruct_in hP hNS hK hKr hKK1 hNb L opts ker raw rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607
  · rw [if_neg m] at cap
    exact obstruct_out hP hNS hK hKr hKK1 hNb rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 n607 m

end KernelRestriction

/-
# The cardinality-nine bound in the analytic branch of Erdős 1052

The physical hypotheses are those of @AlfredMelson's registered #48008 H1.
This component builds on @drdedge's registered Euler and path estimates
(#43421), @sanchan's path decomposition and refinement (#24494), and the
cardinality split by @CBaquero (#42046) and @596050 (#49708). The finite
period-105 calculation weakens the prime-path recurrence in @AlfredMelson's
desk notes #229823, #229827 and #229841. The theorem below rules out ten
kernel primes and leaves the cases of eight and nine open.
-/

/-
A simple prime above the Mersenne prime 131071 pays a smaller path weight
than the unrestricted bound. This excludes eleven or more repeated odd
primes in the indicated 7927-simple branch of Erdős 1052.

The cardinality split is @596050's #49708, from @CBaquero's #42046.
The Euler charge, Mersenne decomposition and kernel-gap helpers below are
from @drdedge's merged #43421 at df45965d1d6bdc6f0ebd7261426c595fa215410e.
The finite parent calculation adapts @sanchan's Erdos1052C19 work in
#24494 at 836a856d065c7015be78cb7fe730e33376464784.
For related prior work, @AlfredMelson reports a stronger bound of seven
in notes #229823, #229827 and #229841 using @sanchan's path decomposition
and a large finite coefficient certificate. The proof here only needs the
single 131071 path refinement and exact rational inequalities.
These arguments build on the registered unitary-balance and path estimates
cited by those authors. The public general theorem below has no dependence on the
pending cardinality split.
-/

/-
Supplier bound for 131071 and rational endpoint for the 7927-simple branch.
The four composite successors and odd-factor split are adapted from registered
Erdos1052C19.T131071_13215 (neighboring H2.R1.H1.R1). The new premise only
requires all odd successor factors at least 17, without a square exclusion.
The endpoint reuses @drdedge #43421 weights with this improved 131071 leaf.
This arithmetic file alone makes no claim about actual UPNs.
-/

namespace Erdos1052CardEleven

private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem supplier131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 17 ≤ r) :
    4194271 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 131071 * 2 ^ e - 1 := by omega
    clear hj hd hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 262141) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524283) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1048567) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2097135) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 131071 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have h17 := hgap r hr hr2 hrp
    generalize 2 ^ e * (r * k) = t at hj hrk
    omega

theorem weight131071_bounds :
    (1 + 1 / 131071 : ℚ) ≤ 131072 / 131071 * (4194272 / 4194270) ∧
    (131072 / 131071 : ℚ) * (4194272 / 4194270) ≤ 131072 / 131070 := by
  norm_num

theorem endpoint_eleven :
    (1048577 / 1048576 : ℚ) *
      ((4 / 3 * (6 / 5 * (20 / 19 * (266000 / 265998)))) *
        (8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))) *
        (32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))) * 1) *
      ((8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) *
        (131072 / 131071 * (4194272 / 4194270)) * (524288 / 524286) *
        (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) *
        (1 / (1 - (4 / 3 * (7866 / 7862) * (4 / (2097 * 14)))))) < 2 := by
  norm_num

end Erdos1052CardEleven

/-
Refinement of @drdedge's merged #43421 `KernelRestriction.obstruct_in`.
Pinned source: https://github.com/lefttosolve2/open-math-agents/blob/df45965d1d6bdc6f0ebd7261426c595fa215410e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.lean
All original normalized balance and path hypotheses are retained, with a fixed
kernel floor 7000. Only the 131071 Mersenne-leaf weight is improved, using the
credited finite successor argument in Parent131071. The permitted smooth
rate increases to 182/1000000, enough for the cardinality 11 Euler bound.
This node theorem is separate from the actual-UPN outer specialization.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_eleven {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 7000 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 182/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 7000 := by omega
  have lim : 7000 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*7000-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem card_le_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (simple : 7927 ∣ n ∧ ¬7927^2 ∣ n) : S.card ≤ 10 := by
  by_contra! large
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have m : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have ker (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - large floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let rate : ℚ := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have compare : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*14) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (11:ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt large
    linarith only [x]
  have bound := mul_le_mul_of_nonneg_left (eu.trans compare) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  have cap : rate ≤ 182/1000000 := by
    change 4/3*(7866/7862)*_ ≤ _
    exact bound.trans (by norm_num)
  have hD := discounted_sum (S:=S) (B:=∅) (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by
    have b := ker z hz
    exact (by decide : 2622≤7000).trans b⟩) (empty_subset _) (by simp)
  have fees : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate := by
    intro U smooth
    simpa only [sum_empty,sub_zero,rate,c] using hD U smooth
  exact obstruct_eleven hP hNS hK hKr hKK1 hNb ker raw rate (lt_of_le_of_lt cap (by norm_num)) cap fees E
    (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m
    ((hmem _).mp m).2.2.2 n607

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction

theorem simple7927 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hcard : 8≤S.card) : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
  by_contra absent
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1,hadm1 z hz⟩
  have ker (r : ℕ) (hr : r ∈ S) : 2622 ≤ r := by
    have w := kernel_min_card hNS hadm2 r hr
    clear * - w hcard
    omega
  have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha ((by decide : 2≤8).trans hcard) (Or.inl rfl) ker (empty_subset _) (by simp)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have endrate : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*11) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (8:ℚ) ≤ S.card := by exact_mod_cast hcard
    linarith only [x]
  have upper := mul_le_mul_of_nonneg_left (eu.trans endrate) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  clear * - lo upper absent
  simp only [sum_empty,sub_zero,if_neg absent] at lo
  split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]

theorem thick_card_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    : S.card ≤ 10 := by
  by_cases ge : 8 ≤ S.card
  · exact card_le_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ge)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge ge)).trans (by decide : 8≤10)

end Erdos1052HighCardinality

/-
# Direct seed primes at dyadic indices nine and ten

The six-prime index-nine list follows @thematthewdunlop-cpu's exact-order
calculation in note #240772; the five-prime index-ten list follows @596050's
note #243053. The latter note uses cutoff250100 and consequently omits270337
from its index-nine list.
The order-divisibility and modular contradiction method is adapted from
@RubberDuckDebug316's registered #41552 `direct_classification`, itself crediting
@adammcarter's #8848 and note #196651. All finite primality exclusions and modular
identities below are kernel checked. No unitary-perfect or product-envelope
claim is made by this arithmetic module.
-/

namespace DirectSeedIndices

private theorem neg_of_root {q a : ℕ} (h : q ∣ 2^a + 1) : (2:ZMod q)^a = -1 := by
  have hv := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hv
  exact eq_neg_of_add_eq_zero_left hv

private theorem neg_one_different {q : ℕ} (h : 2 < q) : (-1:ZMod q) ≠ 1 := by
  intro hx
  have h2 : (2:ZMod q) = 0 := by linear_combination -hx
  have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using h2
  have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
  omega

/-- A seed root at index `t` forces `2^(t+1)` to divide the prime minus one. -/
theorem two_pow_dvd_pred {q t u : ℕ} (hq : q.Prime) (hgt : 2 < q)
    (hr : (2:ZMod q)^(2^t*u) = -1) : 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : ((2:ZMod q)^u)^(2^t) = -1 := by
    rw [← pow_mul, Nat.mul_comm u]
    exact hr
  have ho : orderOf ((2:ZMod q)^u) = 2^(t+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=t)
      (by rw [hx]; exact neg_one_different hgt)
      (by rw [pow_succ, pow_mul, hx]; norm_num)
  have hn : (2:ZMod q) ≠ 0 := by
    intro he
    have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero u hn)

private theorem odd_period_refutes {q b u s : ℕ} (hq : 2 < q) (hs : Odd s)
    (hperiod : (b : ZMod q)^s = 1) (hroot : (b : ZMod q)^u = -1) : False := by
  have hneg : ((b:ZMod q)^u)^s = -1 := by rw [hroot,hs.neg_one_pow]
  rw [←pow_mul, mul_comm u s, pow_mul,hperiod,one_pow] at hneg
  exact neg_one_different hq hneg.symm

private theorem even_root_refutes {q b u v : ℕ} (hq : 2 < q)
    (hu : Odd u) (hv : Even v) (hperiod : (b:ZMod q)^v = -1)
    (hroot : (b:ZMod q)^u = -1) : False := by
  have hneg : ((b:ZMod q)^v)^u = -1 := by rw [hperiod, hu.neg_one_pow]
  rw [←pow_mul, mul_comm v u, pow_mul, hroot, hv.neg_one_pow] at hneg
  exact neg_one_different hq hneg.symm

set_option maxHeartbeats 3000000 in
private theorem candidates_t9 {q : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hmod : 1024 ∣ q-1) :
    q ∈ ({12289,13313,15361,18433,19457,25601,37889,39937,40961,50177,58369,59393,61441,64513,65537,70657,76801,79873,80897,83969,86017,87041,95233,101377,114689,119809,120833,133121,136193,138241,147457,151553,163841,176129,184321,187393,188417,202753,211969,228353,240641,242689,249857,254977,270337,279553} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := hmod
  have hkle : k ≤ 273 := by omega
  have heq : q = 1024*k+1 := by omega
  subst q
  interval_cases k
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num

private theorem exclude_t9_12289 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 12289)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 12289)^512 = 10889 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 12289)^32 = 10952 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=12289) (b:=10889) (v:=6) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_13313 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 13313)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 13313)^512 = 7744 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 13313)^32 = 7114 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=13313) (b:=7744) (s:=13) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_15361 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 15361)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 15361)^512 = 5618 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 15361)^32 = 974 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=15361) (b:=5618) (s:=15) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_18433 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 18433)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 18433)^512 = 2256 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 18433)^32 = 4564 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=18433) (b:=2256) (s:=9) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_19457 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 19457)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 19457)^512 = 14148 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 19457)^32 = 9659 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=19457) (b:=14148) (s:=19) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_25601 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 25601)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 25601)^512 = 15335 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 25601)^32 = 15531 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=25601) (b:=15335) (s:=25) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_37889 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 37889)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 37889)^512 = 26416 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 37889)^32 = 21812 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=37889) (b:=26416) (s:=37) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_39937 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 39937)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 39937)^512 = 34859 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 39937)^32 = 22505 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=39937) (b:=34859) (s:=39) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_40961 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 40961)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 40961)^512 = 24376 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 40961)^32 = 1641 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=40961) (b:=24376) (v:=10) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_50177 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 50177)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 50177)^512 = 38572 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 50177)^32 = 16804 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=50177) (b:=38572) (s:=49) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_58369 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 58369)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 58369)^512 = 43522 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 58369)^32 = 1169 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=58369) (b:=43522) (s:=57) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_59393 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 59393)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 59393)^512 = 29090 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 59393)^32 = 21894 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=59393) (b:=29090) (s:=29) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_64513 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 64513)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 64513)^512 = 9665 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 64513)^32 = 14321 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=64513) (b:=9665) (s:=63) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_65537 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 65537)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 65537)^512 = 1 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 65537)^32 = 1 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=65537) (b:=1) (s:=1) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_70657 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 70657)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 70657)^512 = 47810 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 70657)^32 = 10894 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=70657) (b:=47810) (s:=69) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_76801 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 76801)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 76801)^512 = 70481 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 76801)^32 = 24973 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=76801) (b:=70481) (s:=75) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_80897 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 80897)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 80897)^512 = 80191 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 80897)^32 = 64669 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=80897) (b:=80191) (s:=79) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_83969 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 83969)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 83969)^512 = 18063 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 83969)^32 = 36915 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=83969) (b:=18063) (s:=41) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_86017 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 86017)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 86017)^512 = 37955 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 86017)^32 = 52469 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=86017) (b:=37955) (v:=42) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_87041 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 87041)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 87041)^512 = 41475 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 87041)^32 = 16192 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=87041) (b:=41475) (s:=85) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_95233 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 95233)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 95233)^512 = 28361 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 95233)^32 = 54229 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=95233) (b:=28361) (s:=93) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_101377 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 101377)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 101377)^512 = 99618 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 101377)^32 = 29314 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=101377) (b:=99618) (s:=99) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_114689 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 114689)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 114689)^512 = 110418 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 114689)^32 = 93624 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=114689) (b:=110418) (v:=56) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_119809 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 119809)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 119809)^512 = 24429 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 119809)^32 = 54264 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=119809) (b:=24429) (s:=117) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_136193 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 136193)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 136193)^512 = 30410 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 136193)^32 = 121041 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=136193) (b:=30410) (s:=133) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_138241 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 138241)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 138241)^512 = 85484 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 138241)^32 = 95908 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=138241) (b:=85484) (s:=135) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_147457 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 147457)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 147457)^512 = 93746 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 147457)^32 = 134714 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=147457) (b:=93746) (v:=18) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_151553 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 151553)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 151553)^512 = 20133 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 151553)^32 = 106829 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=151553) (b:=20133) (s:=37) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_163841 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 163841)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 163841)^512 = 85762 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 163841)^32 = 39322 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=163841) (b:=85762) (v:=80) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_176129 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 176129)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 176129)^512 = 17143 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 176129)^32 = 61631 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=176129) (b:=17143) (s:=43) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_184321 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 184321)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 184321)^512 = 19663 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 184321)^32 = 103675 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=184321) (b:=19663) (v:=90) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_187393 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 187393)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 187393)^512 = 171579 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 187393)^32 = 107129 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=187393) (b:=171579) (s:=183) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_188417 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 188417)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 188417)^512 = 67672 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 188417)^32 = 1781 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=188417) (b:=67672) (v:=92) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_202753 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 202753)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 202753)^512 = 109230 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 202753)^32 = 50497 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=202753) (b:=109230) (s:=99) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_211969 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 211969)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 211969)^512 = 60692 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 211969)^32 = 51418 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=211969) (b:=60692) (s:=207) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_228353 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 228353)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 228353)^512 = 96523 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 228353)^32 = 104072 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=228353) (b:=96523) (s:=223) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_240641 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 240641)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 240641)^512 = 214940 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 240641)^32 = 6728 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=240641) (b:=214940) (s:=235) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_242689 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 242689)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 242689)^512 = 156979 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 242689)^32 = 100063 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=242689) (b:=156979) (s:=237) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_254977 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 254977)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 254977)^512 = 108651 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 254977)^32 = 134708 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=254977) (b:=108651) (s:=249) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t9_279553 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 279553)^(512*u) = -1) : False := by
  have hbase : (2:ZMod 279553)^512 = 197673 := by
    rw [show (512:ℕ) = 32*16 by decide, pow_mul,
      show (2:ZMod 279553)^32 = 194557 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=279553) (b:=197673) (s:=273) (by decide)
    (by decide) (by reduce_mod_char) hr

/-- Full prime membership sieve at dyadic index 9 and cutoff 280000. -/
theorem seed_t9 {q u : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hu : Odd u) (hd : q ∣ 2^(2^9*u)+1) :
    q ∈ ({61441,79873,120833,133121,249857,270337} : Finset ℕ) := by
  have hr := neg_of_root hd
  have hmod := two_pow_dvd_pred hq (by omega) hr
  norm_num only [show (2:ℕ)^(9+1) = 1024 by decide] at hmod
  have hc := candidates_t9 hq hlo hhi hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact (exclude_t9_12289 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_13313 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_15361 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_18433 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_19457 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_25601 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_37889 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_39937 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_40961 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_50177 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_58369 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_59393 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t9_64513 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_65537 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_70657 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_76801 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t9_80897 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_83969 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_86017 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_87041 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_95233 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_101377 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_114689 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_119809 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    norm_num
  · subst q
    exact (exclude_t9_136193 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_138241 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_147457 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_151553 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_163841 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_176129 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_184321 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_187393 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_188417 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_202753 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_211969 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_228353 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_240641 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    exact (exclude_t9_242689 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t9_254977 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t9_279553 hu (by simpa only [show (2:ℕ)^9 = 512 by decide] using hr)).elim

/-- Same sieve with the exponent decomposition supplied as an equality. -/
theorem seed_t9_of_eq {q a u : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hu : Odd u) (ha : a=2^9*u) (hd : q ∣ 2^a+1) :
    q ∈ ({61441,79873,120833,133121,249857,270337} : Finset ℕ) := by
  subst a
  exact seed_t9 hq hlo hhi hu hd

set_option maxHeartbeats 3000000 in
private theorem candidates_t10 {q : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hmod : 2048 ∣ q-1) :
    q ∈ ({12289,18433,40961,59393,61441,65537,79873,83969,86017,114689,120833,133121,147457,151553,163841,176129,184321,188417,202753,249857,270337} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := hmod
  have hkle : k ≤ 136 := by omega
  have heq : q = 2048*k+1 := by omega
  subst q
  interval_cases k
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq

private theorem exclude_t10_18433 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 18433)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 18433)^1024 = 2028 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 18433)^32 = 4564 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=18433) (b:=2028) (s:=9) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_59393 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 59393)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 59393)^1024 = 56029 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 59393)^32 = 21894 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=59393) (b:=56029) (s:=29) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_61441 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 61441)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 61441)^1024 = 60425 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 61441)^32 = 57073 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=61441) (b:=60425) (s:=15) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_65537 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 65537)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 65537)^1024 = 1 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 65537)^32 = 1 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=65537) (b:=1) (s:=1) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_79873 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 79873)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 79873)^1024 = 65470 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 79873)^32 = 36340 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=79873) (b:=65470) (s:=39) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_83969 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 83969)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 83969)^1024 = 52404 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 83969)^32 = 36915 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=83969) (b:=52404) (s:=41) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_114689 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 114689)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 114689)^1024 = 5890 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 114689)^32 = 93624 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=114689) (b:=5890) (v:=28) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_120833 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 120833)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 120833)^1024 = 57879 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 120833)^32 = 79144 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=120833) (b:=57879) (s:=59) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_133121 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 133121)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 133121)^1024 = 55561 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 133121)^32 = 84473 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=133121) (b:=55561) (s:=65) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_151553 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 151553)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 151553)^1024 = 84967 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 151553)^32 = 106829 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=151553) (b:=84967) (s:=37) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_163841 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 163841)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 163841)^1024 = 134313 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 163841)^32 = 39322 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=163841) (b:=134313) (v:=40) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_176129 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 176129)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 176129)^1024 = 99277 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 176129)^32 = 61631 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=176129) (b:=99277) (s:=43) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_188417 {u : ℕ} (hu : Odd u)
    (hr : (2:ZMod 188417)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 188417)^1024 = 24399 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 188417)^32 = 1781 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact even_root_refutes (q:=188417) (b:=24399) (v:=46) (by decide)
    hu (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_202753 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 202753)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 202753)^1024 = 192615 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 202753)^32 = 50497 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=202753) (b:=192615) (s:=99) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_249857 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 249857)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 249857)^1024 = 54231 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 249857)^32 = 175323 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=249857) (b:=54231) (s:=61) (by decide)
    (by decide) (by reduce_mod_char) hr

private theorem exclude_t10_270337 {u : ℕ} (_hu : Odd u)
    (hr : (2:ZMod 270337)^(1024*u) = -1) : False := by
  have hbase : (2:ZMod 270337)^1024 = 101765 := by
    rw [show (1024:ℕ) = 32*32 by decide, pow_mul,
      show (2:ZMod 270337)^32 = 123377 by reduce_mod_char]
    reduce_mod_char
  rw [pow_mul,hbase] at hr
  exact odd_period_refutes (q:=270337) (b:=101765) (s:=33) (by decide)
    (by decide) (by reduce_mod_char) hr

/-- Full prime membership sieve at dyadic index 10 and cutoff 280000. -/
theorem seed_t10 {q u : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hu : Odd u) (hd : q ∣ 2^(2^10*u)+1) :
    q ∈ ({12289,40961,86017,147457,184321} : Finset ℕ) := by
  have hr := neg_of_root hd
  have hmod := two_pow_dvd_pred hq (by omega) hr
  norm_num only [show (2:ℕ)^(10+1) = 2048 by decide] at hmod
  have hc := candidates_t10 hq hlo hhi hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    norm_num
  · subst q
    exact (exclude_t10_18433 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t10_59393 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_61441 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_65537 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_79873 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_83969 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t10_114689 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_120833 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_133121 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t10_151553 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_163841 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_176129 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    norm_num
  · subst q
    exact (exclude_t10_188417 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_202753 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_249857 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim
  · subst q
    exact (exclude_t10_270337 hu (by simpa only [show (2:ℕ)^10 = 1024 by decide] using hr)).elim

/-- Same sieve with the exponent decomposition supplied as an equality. -/
theorem seed_t10_of_eq {q a u : ℕ} (hq : q.Prime) (hlo : 2100 ≤ q)
    (hhi : q < 280000) (hu : Odd u) (ha : a=2^10*u) (hd : q ∣ 2^a+1) :
    q ∈ ({12289,40961,86017,147457,184321} : Finset ℕ) := by
  subst a
  exact seed_t10 hq hlo hhi hu hd

end DirectSeedIndices

/-
# Finite-candidate envelopes for the pure-direct exponent branch

The t=9 candidate list and cardinality13 numerical obstruction are due to
@thematthewdunlop-cpu, desk note240772 on #41552.H1.  The t=10 candidate list
is due to @596050, desk note243053 (reported there as exact native computation).
This module assumes the finite-list coverage and proves the rational envelopes;
it does not claim to perform the order or primality sieves producing those lists.

The generic product-majorant proof is reproduced from the previously checked
UnitaryParityBudget.product_majorant (ProductMajorant.clean.lean).  Dividing
by the common tail factor makes omitted candidates harmless: each candidate
ratio is at least1, and unused cardinal slots are padded by the tail factor.
-/

namespace Erdos1052DirectEnvelope

theorem product_majorant {ι : Type*} [DecidableEq ι]
    (P S : Finset ι) (f g : ι → ℚ) (u : ℚ) (b : ℕ)
    (hP : P.card ≤ b) (hS : S.card ≤ b) (hu : 1 ≤ u)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hsmall : ∀ p ∈ P, p ∈ S → f p ≤ g p)
    (hlarge : ∀ p ∈ P, p ∉ S → f p ≤ u)
    (hg : ∀ p ∈ S, u ≤ g p) :
    ∏ p ∈ P, f p ≤ (∏ p ∈ S, g p) * u ^ (b - S.card) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hratio : (∏ p ∈ P, f p / u) ≤ ∏ p ∈ S, g p / u := by
    calc
      (∏ p ∈ P, f p / u) ≤ ∏ p ∈ P, (if p ∈ S then g p / u else 1) := by
        apply Finset.prod_le_prod (fun p hp => div_nonneg (hf p hp) hu0.le)
        intro p hp
        split_ifs with hs
        · exact div_le_div_of_nonneg_right (hsmall p hp hs) hu0.le
        · exact (div_le_one hu0).mpr (hlarge p hp hs)
      _ = ∏ p ∈ P ∩ S, g p / u := Finset.prod_ite_mem P S _
      _ ≤ ∏ p ∈ S, g p / u :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p hp => div_nonneg (hu0.le.trans (hg p (Finset.mem_inter.mp hp).2)) hu0.le)
          (fun p hp _ => (one_le_div hu0).mpr (hg p hp))
  simp only [Finset.prod_div_distrib, Finset.prod_const] at hratio
  have hnonneg : 0 ≤ (∏ p ∈ S, g p) / u ^ S.card := by
    exact div_nonneg (Finset.prod_nonneg fun p hp => hu0.le.trans (hg p hp))
      (pow_nonneg hu0.le _)
  calc
    (∏ p ∈ P, f p) ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ P.card :=
      (div_le_iff₀ (pow_pos hu0 _)).mp hratio
    _ ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hP) hnonneg
    _ = (∏ p ∈ S, g p) * u ^ (b - S.card) := by
      conv_lhs => arg 2; rw [show b = S.card + (b - S.card) by omega, pow_add]
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hu0.ne')]

theorem finite_candidate_envelope (S Q : Finset ℕ) (L b : ℕ)
    (hL : 0 < L) (hcard : S.card ≤ b) (hQcard : Q.card ≤ b)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ L)
    (hcover : ∀ z ∈ S, z < L → z ∈ Q) :
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤
      (∏ q ∈ Q, (1 + 5 / (q : ℚ))) * (1 + 5 / (L : ℚ)) ^ (b - Q.card) := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  refine product_majorant S Q (fun z => 1 + 5 / (z : ℚ))
    (fun z => 1 + 5 / (z : ℚ)) (1 + 5 / (L : ℚ)) b hcard hQcard
    (by
      have : (0 : ℚ) ≤ 5 / (L : ℚ) := by positivity
      linarith)
    (fun _ _ => by positivity) (fun _ _ _ => le_rfl) ?_ ?_
  · intro z hz hout
    have hLz : L ≤ z := by
      by_contra h
      exact hout (hcover z hz (by omega))
    have hLzq : (L : ℚ) ≤ z := by exact_mod_cast hLz
    simpa only [add_comm] using add_le_add_left
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) hLq hLzq) 1
  · intro q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1
    have hqL : (q : ℚ) ≤ L := by exact_mod_cast (hQ q hq).2
    simpa only [add_comm] using add_le_add_left
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) hq0 hqL) 1

/-- This reproduces the stronger cardinality13 envelope in note240772. -/
theorem t9_product_lt {S : Finset ℕ} (hcard : S.card ≤ 13)
    (hcover : ∀ z ∈ S, z < 280000 →
      z ∈ ({61441,79873,120833,133121,249857,270337} : Finset ℕ)) :
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) < 2501 / 2500 := by
  have hbound := finite_candidate_envelope S
    {61441,79873,120833,133121,249857,270337} 280000 13 (by decide) hcard
    (by decide) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) hcover
  refine lt_of_le_of_lt hbound ?_
  norm_num

theorem t9_impossible {S : Finset ℕ} (hcard : S.card ≤ 7)
    (hcover : ∀ z ∈ S, z < 280000 →
      z ∈ ({61441,79873,120833,133121,249857,270337} : Finset ℕ))
    (hthick : (2501 : ℚ) / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : False :=
  (not_lt_of_ge (t9_product_lt (hcard.trans (by decide)) hcover).le) hthick

/-- The four remaining candidates are insufficient even with twelve total slots. -/
theorem t10_without_12289_product_lt {S : Finset ℕ} (hcard : S.card ≤ 12)
    (hcover : ∀ z ∈ S, z < 280000 →
      z ∈ ({12289,40961,86017,147457,184321} : Finset ℕ))
    (hmissing : 12289 ∉ S) :
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) < 2501 / 2500 := by
  have hcover' : ∀ z ∈ S, z < 280000 →
      z ∈ ({40961,86017,147457,184321} : Finset ℕ) := by
    intro z hz hlt
    have hz0 : z ≠ 12289 := fun eq => hmissing (eq ▸ hz)
    simpa only [Finset.mem_insert, Finset.mem_singleton, hz0, false_or] using
      hcover z hz hlt
  have hbound := finite_candidate_envelope S
    {40961,86017,147457,184321} 280000 12 (by decide) hcard
    (by decide) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hcover'
  refine lt_of_le_of_lt hbound ?_
  norm_num

theorem t10_forces_12289 {S : Finset ℕ} (hcard : S.card ≤ 7)
    (hcover : ∀ z ∈ S, z < 280000 →
      z ∈ ({12289,40961,86017,147457,184321} : Finset ℕ))
    (hthick : (2501 : ℚ) / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : 12289 ∈ S := by
  by_contra hmissing
  exact (not_lt_of_ge
    (t10_without_12289_product_lt (hcard.trans (by decide)) hcover hmissing).le) hthick

end Erdos1052DirectEnvelope

/- At dyadic index ten, a direct 12289 seed requires that the odd part
of the binary exponent be congruent to three modulo six. The candidate
and the divisibility requirement were reported by @596050 in note #243053. -/
namespace DirectSeedIndices

theorem odd_part_mod_six_of_12289 {u : ℕ}
    (seed : 12289 ∣ 2^(2^10*u)+1) : u%6=3 := by
  have z := (ZMod.natCast_eq_zero_iff _ 12289).mpr seed
  push_cast at z
  rw [pow_mul] at z
  let x : ZMod 12289 := 2^(2^10 : ℕ)
  change x^u+1=0 at z
  have cycle : x^6=1 := by dsimp [x]; decide +kernel
  have reduce : x^u=x^(u%6) := by
    calc
      x^u = x^(u%6+6*(u/6)) := congrArg (x^·) (Nat.mod_add_div u 6).symm
      _ = _ := by rw [pow_add,pow_mul,cycle,one_pow,mul_one]
  rw [reduce] at z
  have bound := Nat.mod_lt u (by decide : 0<6)
  have cases : ∀ m < 6, x^m+1=0 → m=3 := by
    intro m hm
    interval_cases m <;> dsimp [x] <;> decide +kernel
  exact cases _ bound z

theorem three_dvd_odd_part_of_12289 {u : ℕ}
    (seed : 12289 ∣ 2^(2^10*u)+1) : 3∣u := by
  have residue := odd_part_mod_six_of_12289 seed
  omega

end DirectSeedIndices

/- Consequences of the direct-seed support hypothesis at dyadic indices nine and ten. -/
namespace DirectSeedAnalytic

theorem high_indices {S : Finset ℕ} {a : ℕ}
    (prime : ∀ z∈S, Nat.Prime z) (floor : ∀ z∈S, 2100≤z)
    (card : S.card≤10) (thick : (2501:ℚ)/2500 < ∏ z∈S, (1+5/(z:ℚ)))
    (pure : ∀ z∈S, z<280000 → z∣2^a+1) :
    (∀ u : ℕ, a=2^9*u → Odd u → False) ∧
    (∀ u : ℕ, a=2^10*u → Odd u → 12289∈S ∧ u%6=3) := by
  constructor
  · intro u eq hu
    have cover := fun z (hz : z∈S) (lt : z<280000) =>
      DirectSeedIndices.seed_t9_of_eq (prime z hz) (floor z hz) lt hu eq (pure z hz lt)
    exact (not_lt_of_ge (Erdos1052DirectEnvelope.t9_product_lt (card.trans (by decide)) cover).le) thick
  · intro u eq hu
    have cover := fun z (hz : z∈S) (lt : z<280000) =>
      DirectSeedIndices.seed_t10_of_eq (prime z hz) (floor z hz) lt hu eq (pure z hz lt)
    have mem : 12289∈S := by
      by_contra no
      exact (not_lt_of_ge (Erdos1052DirectEnvelope.t10_without_12289_product_lt
        (card.trans (by decide)) cover no).le) thick
    refine ⟨mem,DirectSeedIndices.odd_part_mod_six_of_12289 ?_⟩
    simpa only [← eq] using pure 12289 mem (by decide)

theorem physical_high_indices {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<1899 →
       q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n) (ha : 48≤padicValNat 2 n)
    (thick : (2501:ℚ)/2500 < ∏ z∈S, (1+5/(z:ℚ)))
    (pure : ∀ z∈S, z<280000 → z∣2^(padicValNat 2 n)+1) :
    (∀ u : ℕ, padicValNat 2 n=2^9*u → Odd u → False) ∧
    (∀ u : ℕ, padicValNat 2 n=2^10*u → Odd u → 12289∈S ∧ u%6=3) := by
  have primes := fun z (hz : z∈S) => ((hS z).mp hz).1
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨primes z hz,(adm z hz).1,(adm z hz).2⟩) fat
  have card := Erdos1052HighCardinality.thick_card_ten hn hS adm fat
    h3 h5 h7 h19 h31 small h223 h991 h1783 ha
  exact high_indices primes floor card thick pure

end DirectSeedAnalytic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1

theorem high_dyadic_split {a : ℕ} (h512 : 512 ∣ a) (h2048 : ¬2048 ∣ a) :
    (∃ u : ℕ, a=2^9*u ∧ Odd u) ∨ (∃ u : ℕ, a=2^10*u ∧ Odd u) := by
  obtain ⟨v,hv⟩ := h512
  by_cases hod : v%2=1
  · exact Or.inl ⟨v, by simpa using hv, Nat.odd_iff.mpr hod⟩
  · refine Or.inr ⟨v/2, ?_, Nat.odd_iff.mpr ?_⟩
    · norm_num
      omega
    · by_contra h
      apply h2048
      exact ⟨v/4, by omega⟩

def H1 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    (¬2048 ∣ padicValNat 2 n) → (¬512 ∣ padicValNat 2 n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → 12289 ∈ S → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    (¬2048 ∣ padicValNat 2 n) →
    ∀ u : ℕ, padicValNat 2 n = 1024*u → Odd u → u%6=3 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := by
  intro low high
  obtain ⟨B,hB⟩ := high
  intro r
  obtain ⟨A,hA⟩ := low r
  refine ⟨max A B,?_⟩
  intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hres h16 h64 h31 small
    h223 h991 h1783 h48 thick h20 hr hrlim pure h2048
  by_cases h512 : 512 ∣ padicValNat 2 n
  · have split := DirectSeedAnalytic.physical_high_indices hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 h48 thick pure
    rcases high_dyadic_split h512 h2048 with ⟨u,eq,odd⟩ | ⟨u,eq,odd⟩
    · exact (split.1 u eq odd).elim
    · obtain ⟨mem,residue⟩ := split.2 u eq odd
      have bound := hB n hn hsq S hS adm fat h4 h3 h5 h7 h19 hres h16 h64 h31 small
        h223 h991 h1783 h48 thick h20 mem pure h2048 u (by simpa using eq) odd residue
      exact bound.trans (le_max_right A B)
  · exact (hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hres h16 h64 h31 small
      h223 h991 h1783 h48 thick h20 hr hrlim pure h2048 h512).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1
