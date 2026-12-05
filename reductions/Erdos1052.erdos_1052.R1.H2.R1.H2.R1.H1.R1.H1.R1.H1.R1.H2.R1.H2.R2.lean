import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# A prime forced by eighteen repeated odd primes

In this branch of the unitary perfect number problem, a large set of repeated
odd primes forces the simple prime 3967. Below 22059 only four additional
simple primes are possible, and 7933 and 8191 cannot occur together.

The path weights in `large_kernel_excludes` refine the proof of
`Erdos1052C16.node607_thin` in the merged 223-family reduction. We distinguish
the first possible parents of 607 and 31 and estimate their respective
successors. The smooth-divisor mass is bounded directly by the cardinality
in the admissibility product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16


/-- The branch with at most seventeen repeated odd primes. -/
def H1 : Prop :=
  ∀ r : ℕ, (2626 ≤ r ∧ r ≤ 490000 ∧ r.Prime ∧ r≠137089) → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 17 → r∈S → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n → 67280421310721^8 ∣ n →
    n.factorization 137089 % 4 ≠ 2 →
    n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 →
    n.factorization 137089 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

/-- The branch with the forced simple prime and its finite support restrictions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    223 ∣ n → 607 ∣ n → 
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    18 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 128 = 64 →
    ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n → 67280421310721^8 ∣ n →
    n.factorization 137089 % 4 ≠ 2 →
    n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 →
    n.factorization 137089 % 256 ≠ 128 →
    n.factorization 3967 = 1 → (7933 ∣ n → ¬8191 ∣ n) →
    (∀ q : ℕ, q.Prime → q∣n → q < 22059 →
      (11030 ≤ q ∧ q^2∣n) ∨ q ∈ ({2,3,5,7,19,31,223,607,3967,7933,8191,16381,19423}:Finset ℕ)) →
    padicValNat 2 n ≤ A

theorem single_card_bound {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, S.card + 3 ≤ q)
    (hprod : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * (S.card + 3) ≤ 4 * (p + 1) := by
  have hle (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hs q hq
  have hcard : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hone (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    have := hle q hq
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) hsub
    (fun q hq => (hone q (hsub hq)).trans' (by norm_num)) (fun q hq _ => hone q hq)
  rw [Finset.prod_singleton] at h
  have hlim := h.trans hprod
  have := hle p hp
  rw [div_le_iff₀ (by linarith)] at hlim
  exact_mod_cast (show 2101 * ((S.card : ℚ) + 3) ≤ 4 * ((p : ℚ) + 1) by linarith)

/-- After the first possible parent of 607, the next multiplier must contain an odd prime. -/
private theorem after607 {p : ℕ} (hp : 19423 ≤ p) (hd : 607 ∣ p+1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 607 ≤ r) :
    p = 19423 ∨ 37633 ≤ p := by
  by_contra! no
  obtain ⟨k,hk⟩ := hd
  have lo : 32 < k := by omega
  have hi : k < 62 := by omega
  have tab : ∀ i : Fin 62, 32 < i.val → ∃ r ∈ i.val.primeFactors, r ≠ 2 := by decide +kernel
  obtain ⟨r,rm,ne⟩ := tab ⟨k,hi⟩ lo
  have rd := Nat.dvd_of_mem_primeFactors rm
  have bound := Nat.le_of_dvd (by omega : 0 < k) rd
  have big := hmin r (Nat.prime_of_mem_primeFactors rm) ne (rd.trans (hk ▸ dvd_mul_left k 607))
  omega

/-- For a parent of 31, conservation of its single copy rules out a second factor of 31. -/
private theorem after31 {p : ℕ} (hp : 37633 ≤ p) (hd : 31 ∣ p+1)
    (sq : ¬31*31 ∣ p+1)
    (hs : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r=31 ∨ r=223 ∨ r=607 ∨ 2100≤r) :
    p = 37633 ∨ 55303 ≤ p := by
  by_contra! no
  obtain ⟨k,hk⟩ := hd
  have lo : 1214 < k := by omega
  have hi : k < 1784 := by omega
  have tab : ∀ i : Fin 1784, 1214 < i.val →
      ∃ r ∈ i.val.primeFactors, r ≠ 2 ∧ r ≠ 223 ∧ r ≠ 607 := by decide +kernel
  obtain ⟨r,rm,ne,n223,n607⟩ := tab ⟨k,hi⟩ lo
  have rd := Nat.dvd_of_mem_primeFactors rm
  have bound := Nat.le_of_dvd (by omega : 0 < k) rd
  have big := hs r (Nat.prime_of_mem_primeFactors rm) ne (rd.trans (hk ▸ dvd_mul_left k 31))
  have eq : r=31 := by omega
  subst r
  exact sq (hk ▸ Nat.mul_dvd_mul_left 31 rd)

private theorem eight_step {c p : ℕ} (hc : 7 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (not3 : ¬3 ∣ p+1)
    (table : ∀ k : Fin 8, 3 ∣ c*k.val ∨ 2 ∣ c*k.val-1 ∨ 3 ∣ c*k.val-1 ∨ 5 ∣ c*k.val-1) : 8*c-1 ≤ p := by
  obtain ⟨k,hk⟩ := hd
  by_contra! low
  have lt : k < 8 := by
    by_contra! ge
    have := Nat.mul_le_mul_left c ge
    rw [Nat.mul_comm c 8] at this
    omega
  have eq : c*k-1=p := by omega
  have large := Nat.le_of_dvd (show 0 < p+1 by omega) (show c ∣ p+1 from ⟨k,hk⟩)
  have tab : 3 ∣ c*k ∨ 2 ∣ c*k-1 ∨ 3 ∣ c*k-1 ∨ 5 ∣ c*k-1 := table ⟨k,lt⟩
  rw [eq,←hk] at tab
  rcases tab with h | h | h | h
  · exact not3 h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h; omega

/-- A large repeated-prime set gives a small sum over all integers supported on that set. -/
private theorem smooth_mass {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2622 ≤ z ∧ N.card + 3 ≤ z)
    (hc : 18 ≤ N.card)
    (upper : ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4/3 * (7866/7862) * (4/(21*2097)) := by
  classical
  have hUge (u) (hu : u ∈ U) : 2622 ≤ u := by
    obtain ⟨nz,ne,pr⟩ := hU u hu
    exact (hN _ (pr _ (Nat.minFac_prime ne) (Nat.minFac_dvd u))).2.1.trans
      (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have weight : (∑ u ∈ U, (if u % 3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤
      ∑ u ∈ U, (4/3*(7866/7862))*(1/(u:ℚ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have h := xw_le (c:=2622) (by norm_num) (hUge u hu)
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at weight
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have recip := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero,fun r pr hd => absurd (Nat.le_of_dvd one_pos hd) (by have := pr.two_le; omega)⟩
    · obtain ⟨nz,_,d⟩ := hU u hu
      exact ⟨nz,d⟩)
  rw [Finset.sum_insert h1U] at recip
  simp only [Nat.cast_one,div_one] at recip
  let v := fun z : ℕ => (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ)))-1
  have hpos (z) (hz : z ∈ N) : 0 < (z:ℚ)-2-(N.card:ℚ) := by
    have h : (N.card:ℚ)+3 ≤ z := by exact_mod_cast (hN z hz).2.2
    linarith
  have form (z) (hz : z ∈ N) : v z = ((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    dsimp [v]
    field_simp [(hpos z hz).ne']
    <;> ring
  have pos (z) (hz : z ∈ N) : 0 ≤ v z := by
    rw [form z hz]
    exact div_nonneg (by positivity) (hpos z hz).le
  have coef : (18:ℚ) ≤ (N.card:ℚ) := by exact_mod_cast hc
  have each (z) (hz : z ∈ N) : (z:ℚ)/((z:ℚ)-1) ≤ 1+(1/21)*v z := by
    have hden := hpos z hz
    have hzlo : (2622:ℚ) ≤ z := by exact_mod_cast (hN z hz).2.1
    have base : (0:ℚ) < (z:ℚ)-1 := by linarith
    have step : 1/((z:ℚ)-1) ≤ 1/((z:ℚ)-2-(N.card:ℚ)) :=
      le_of_lt (one_div_lt_one_div_of_lt hden (by linarith))
    have coefficient : (1:ℚ) ≤ (1/21)*((N.card:ℚ)+3) := by linarith
    rw [form z hz, show (z:ℚ)/((z:ℚ)-1)=1+1/((z:ℚ)-1) by field_simp [base.ne'] <;> ring]
    apply add_le_add le_rfl
    exact step.trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right coefficient hden.le)
  have hprod := Finset.prod_le_prod (s:=N) (f:=fun z : ℕ => (z:ℚ)/((z:ℚ)-1))
    (fun z hz => div_nonneg (by positivity) (by have := hpos z hz; linarith)) each
  have interp := prod_one_add_mul_le N v (1/21) (by norm_num) (by norm_num) pos
  have heq : (∏ z ∈ N, (1+v z)) = ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at interp
  have mass : ∑ u ∈ U, 1/(u:ℚ) ≤ 4/(21*2097) := by linarith [recip.trans (hprod.trans interp)]
  exact weight.trans (mul_le_mul_of_nonneg_left mass (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- A refinement of the parent file's `node607_thin` path estimate.
The two extra weights distinguish the first possible successors of 607 and 31. -/
private theorem large_kernel_excludes {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * (4/(21*2097)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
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
      by_cases e607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (55304 / 55302) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424 / 19423 * (155384 / 155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (55304 / 55302) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424 / 19423 * (155384 / 155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31, if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423
    · subst p; rw [b19423]; norm_num
    by_cases e37633 : p = 37633
    · subst p; rw [b37633]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * (4/(21*2097))) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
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
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rcases after607 hge hd (fun r hr ne rd => if hrN : r ∈ N then by have := hNb r hrN; omega
        else hmin r hr ne hrN rd) with rfl | g
      · rw [b607,b19423]; norm_num
      · rw [b607]
        exact step_ge (t:=37633) (by norm_num) g (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have small : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r :=
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        small
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rcases after31 hge hd (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp) small with rfl | g
      · rw [b31,b37633]; norm_num
      · rw [b31]
        exact step_ge (t:=55303) (by norm_num) g (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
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
    by_cases e19423 : c = 19423
    · subst c
      have bound : 8*19423-1 ≤ p := eight_step (by decide) (hP p hp).1 hd (by
        intro hh
        have e := T3 p hp hh
        have := Nat.le_of_dvd (show 0 < p+1 by omega) hd
        omega) (by decide +kernel)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst c
      have bound : 8*37633-1 ≤ p := eight_step (by decide) (hP p hp).1 hd (by
        intro hh
        have e := T3 p hp hh
        have := Nat.le_of_dvd (show 0 < p+1 by omega) hd
        omega) (by decide +kernel)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Below twice the smallest repeated prime, every odd prime divisor of a
simple prime's successor must itself be simple. -/
private theorem sieve_simple {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime ∧ p≠2)
    (small : ∀ p ∈ P, p<2100 → p ∈ ({3,5,7,19,31,223,607}:Finset ℕ))
    (child : ∀ p ∈ P, ∀ r, r.Prime → r≠2 → r∣p+1 → r<11030 → r∈P)
    (donor : ∀ p ∈ P, 2100 ≤ p → ∀ r ∈ ({3,5,7,19,31}:Finset ℕ), r∣p+1 → p=3967) :
    ∀ p ∈ P, p < 22059 → p ∈ ({3,5,7,19,31,223,607,3967,7933,8191,16381,19423}:Finset ℕ) := by
  let A : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,8191,16381,19423}
  let R : Finset ℕ := {1,223,607,3967,7933,8191,16381,19423}
  have table : ∀ i : Fin 15, ∀ r ∈ R, 2100 ≤ 2^i.val*r-1 → 2^i.val*r-1 < 22059 →
      2 ∣ (2^i.val*r-1) ∨ 3 ∣ (2^i.val*r-1) ∨ 5 ∣ (2^i.val*r-1) ∨ 2^i.val*r-1 ∈ A := by decide +kernel
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem limit
    change p ∈ A
    by_cases low : p<2100
    · exact (by decide : ({3,5,7,19,31,223,607}:Finset ℕ) ⊆ A) (small p mem low)
    by_cases done3967 : p=3967
    · subst p; decide
    obtain ⟨pp,p2⟩ := pr p mem
    obtain ⟨k,b,bo,split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
    have bp : 0<b := by obtain ⟨j,h⟩ := bo; omega
    have po := pp.odd_of_ne_two p2
    have kpos : 1 ≤ k := by
      by_contra! no
      have k0 : k=0 := by omega
      rw [k0,pow_zero,one_mul] at split
      obtain ⟨i,hi⟩ := po
      obtain ⟨j,hj⟩ := bo
      omega
    have ble : 2*b ≤ p+1 := by
      rw [split]
      exact Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) kpos)
    have klt : k<15 := by
      by_contra! large
      have hpow : 2^15 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) large
      have one : 2^k ≤ 2^k*b := Nat.le_mul_of_pos_right _ bp
      omega
    have sub (r) (rp : r.Prime) (rd : r ∣ b) : 223 ≤ r ∧ r ∈ R := by
      have rle := Nat.le_of_dvd bp rd
      have r2 : r≠2 := by
        rintro rfl
        obtain ⟨j,hj⟩ := bo
        omega
      have divides := rd.trans (show b ∣ p+1 by rw [split]; exact dvd_mul_left ..)
      have rm := child p mem r rp r2 divides (by omega)
      have ra : r∈A := ih r (by omega) rm (by omega)
      have away : r ∉ ({3,5,7,19,31}:Finset ℕ) := fun rr => done3967 (donor p mem (by omega) r rr divides)
      have remainder : A \ ({3,5,7,19,31}:Finset ℕ) ⊆ R.filter (223 ≤ ·) := by decide
      obtain ⟨rmem,rlo⟩ := Finset.mem_filter.mp (remainder (Finset.mem_sdiff.mpr ⟨ra,away⟩))
      exact ⟨rlo,rmem⟩
    have br : b∈R := by
      by_cases unit : b=1
      · subst b; decide
      have info := sub b.minFac (Nat.minFac_prime unit) (Nat.minFac_dvd b)
      have prime : b.Prime := by
        by_contra notprime
        have hsq := Nat.minFac_sq_le_self bp notprime
        have lower := Nat.pow_le_pow_left info.1 2
        omega
      exact (sub b prime (dvd_refl _)).2
    have eq : 2^k*b-1=p := by omega
    have out := table ⟨k,klt⟩ b br (show 2100 ≤ 2^k*b-1 by omega) (show 2^k*b-1 < 22059 by omega)
    change 2 ∣ 2^k*b-1 ∨ 3 ∣ 2^k*b-1 ∨ 5 ∣ 2^k*b-1 ∨ 2^k*b-1 ∈ A at out
    rw [eq] at out
    rcases out with bad | bad | bad | good
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp bad; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp bad; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp bad; omega
    · exact good

set_option maxHeartbeats 800000 in
/-- With at least eighteen repeated odd primes, the simple prime 3967 is
forced. The possible simple primes up to 22058 form an explicit short list. -/
private theorem classify {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm1 : ∀ z∈S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (count : 18 ≤ S.card) (hm : 48 ≤ padicValNat 2 n)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n)
    (h31 : 31∣n) (h223 : 223∣n) (h607 : 607∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) :
    n.factorization 3967 = 1 ∧ (7933 ∣ n → ¬8191 ∣ n) ∧
    ∀ q : ℕ, q.Prime → q∣n → q < 22059 →
      (11030 ≤ q ∧ q^2∣n) ∨ q ∈ ({2,3,5,7,19,31,223,607,3967,7933,8191,16381,19423}:Finset ℕ) := by
  classical
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have floor (z) (hz : z∈S) : 11030 ≤ z := by
    have key := single_card_bound hz (fun w hw => (hadm1 w hw).2) hadm2
    clear * - key count
    omega
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨edge, _, unique, _, _, _, _, _⟩ := facts hP hK E
  have outside (p) (lt : p<11030) : p∉S := fun hp => lt.not_ge (floor p hp)
  have mem (p) (hp : p.Prime) (hd : p∣n) (lt : p<11030) (ne : p≠2) : p∈P :=
    (hmem p).mpr ⟨hp,ne,hd,outside p lt⟩
  have m3 := mem 3 (by decide) h3 (by decide) (by decide)
  have m5 := mem 5 (by decide) h5 (by decide) (by decide)
  have m7 := mem 7 (by decide) h7 (by decide) (by decide)
  have m19 := mem 19 (by decide) h19 (by decide) (by decide)
  have m31 := mem 31 (by decide) h31 (by decide) (by decide)
  have m223 := mem 223 (by norm_num) h223 (by decide) (by decide)
  have m607 := mem 607 (by norm_num) h607 (by decide) (by decide)
  have T3 (p) (hp : p∈P) (hd : 3∣p+1) := unique 3 (by decide) (by decide)
    (outside 3 (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p) (hp : p∈P) (hd : 5∣p+1) := unique 5 (by decide) (by decide)
    (outside 5 (by decide)) p hp 19 m19 hd (by decide)
  have sm (p) (hp : p∈P) (lt : p<2100) : p∈({3,5,7,19,31,223,607}:Finset ℕ) := by
    have cases := hsmall p (hP p hp).1 ((hmem p).mp hp).2.2.1 lt
    simpa only [Finset.mem_insert,Finset.mem_singleton] using cases.resolve_left (hP p hp).2
  have sm152 (p) (hp : p∈P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    have small := sm p hp (lt.trans (by decide : 152 < 2100))
    simp only [Finset.mem_insert,Finset.mem_singleton] at small
    clear * - small lt
    omega
  have m3967 : 3967 ∈ P := by
    by_contra no
    exact large_kernel_excludes hP hNS hK hKr hKK1 hNb
      (smooth_mass (fun z hz => ⟨(hNS z hz).1,(by decide : 2622 ≤ 11030).trans (floor z hz),(hadm1 z hz).2⟩) count hadm2)
      E ((by decide : 20 ≤ 48).trans hm) T3 T5 sm152 m3 m5 m7 m19 m31 m223 m607 no
  have val : n.factorization 3967=1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.Erdos1052FermatBranch.simpleOfNotSquare h.2.ne' (by norm_num) ((hmem _).mp m3967).2.2.1
      (fun sq => outside 3967 (by decide) ((hS _).mpr ⟨by norm_num,by decide,sq⟩))
  refine ⟨val,?_,?_⟩
  · intro h7933 h8191
    have m7933 := mem 7933 (by norm_num) h7933 (by decide) (by decide)
    have m8191 := mem 8191 (by norm_num) h8191 (by decide) (by decide)
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,8191}
    have sub : F ⊆ P := by
      intro p hp
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have abound := S_abund hP (K_pos hNS hK) hKK1 E sub
    exact (by decide +kernel : ¬ ((∏ p∈F, (p+1)) < 2*(∏ p∈F, p))) abound
  · intro q qp qn qlt
    by_cases two : q=2
    · subst q; right; decide
    by_cases qm : q∈S
    · exact Or.inl ⟨floor q qm,((hS q).mp qm).2.2⟩
    right
    have dq (p) (mp : p∈P) (lo : 2100 ≤ p) (r) (rs : r∈({3,5,7,19,31}:Finset ℕ)) (rd : r∣p+1) :
        p=3967 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at rs
      rcases rs with rfl | rfl | rfl | rfl | rfl
      · have e := T3 p mp rd; clear * - e lo; omega
      · have e := T5 p mp rd; clear * - e lo; omega
      · have e := unique 7 (by decide) (by decide) (outside 7 (by decide)) p mp 223 m223 rd (by decide)
        clear * - e lo
        omega
      · have e := unique 19 (by decide) (by decide) (outside 19 (by decide)) p mp 607 m607 rd (by decide)
        clear * - e lo
        omega
      · exact unique 31 (by decide) (by decide) (outside 31 (by decide)) p mp 3967 m3967 rd (by decide)
    exact Finset.mem_insert_of_mem (sieve_simple hP sm (fun p mp r rp r2 rd lt =>
      edge r rp r2 (outside r lt) p mp rd) dq q ((hmem q).mpr ⟨qp,two,qn,qm⟩) qlt)

/-- A bounded number of repeated primes cannot supply the lower product if
all primes other than 137089 exceed the cutoff. -/
private theorem small_companion {S : Finset ℕ} (fixed : 137089 ∈ S) (card : S.card ≤ 17)
    (pr : ∀ p ∈ S, p.Prime ∧ 2626 ≤ p)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) :
    ∃ r, (2626 ≤ r ∧ r ≤ 490000 ∧ Nat.Prime r ∧ r≠137089) ∧ r∈S := by
  classical
  by_contra no
  have big (p) (pm : p∈S.erase 137089) : 490000 ≤ p := by
    obtain ⟨ne,sm⟩ := Finset.mem_erase.mp pm
    by_contra! lo
    exact no ⟨p,⟨(pr p sm).2,lo.le,(pr p sm).1,ne⟩,sm⟩
  have sub := Finset.prod_le_prod (s:=S.erase 137089)
    (f:=fun z : ℕ => (1+5/(z:ℚ))) (g:=fun _ => (1+5/490000:ℚ))
    (fun p _ => by positivity) (fun p pm => by
      have h : (490000:ℚ) ≤ p := by exact_mod_cast big p pm
      gcongr)
  rw [Finset.prod_const] at sub
  have low : (S.erase 137089).card ≤ 16 := by rw [Finset.card_erase_of_mem fixed]; omega
  have pbound := sub.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ (1+5/490000:ℚ)) low)
  have eq := Finset.mul_prod_erase S (fun z : ℕ => 1+5/(z:ℚ)) fixed
  rw [← eq] at thick
  have lower := mul_le_mul_of_nonneg_left pbound (by norm_num : 0 ≤ (1+5/((137089:ℕ):ℚ)))
  exact (not_lt_of_ge (lower.trans (by norm_num))) thick

/-- The two product bounds put a uniform ceiling on the number of repeated odd primes. -/
private theorem count_ceiling {S : Finset ℕ}
    (admissible : ∀ z ∈ S, S.card+3 ≤ z)
    (upper : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48:ℚ) ≤ (S.card:ℚ)+3 := by exact_mod_cast (show 48 ≤ S.card+3 by omega)
  let v := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))-1
  have base (z) (hz : z∈S) : (S.card:ℚ)+3 ≤ z := by exact_mod_cast admissible z hz
  have pos (z) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith [base z hz]
  have eq (z) (hz : z∈S) : v z = ((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne'] <;> ring
  have nonneg (z) (hz : z∈S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z∈S) : 1+5/(z:ℚ) ≤ 1+(5/48)*v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc
      5/(z:ℚ) ≤ 5/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
          have h : (0:ℚ) ≤ S.card := by positivity
          linarith only [h])
      _ ≤ 5/48*((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s:=S) (fun z (_ : z∈S) => (show (0:ℚ) ≤ 1+5/(z:ℚ) by positivity)) each
  have step := prod_one_add_mul_le S v (5/48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z∈S, (1+v z)) = ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]

/-- Modular non-equality used in Adam Carter’s Lucas certificate for the Fermat cofactor. -/
private theorem cofactor_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private theorem cofactor_prime : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cofactor_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cofactor_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cofactor_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cofactor_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cofactor_ne_one (by norm_num)

private theorem at_least_eight {x : ℕ} (pos : 0 < x) (odd : x % 2 ≠ 1)
    (two : x % 4 ≠ 2) (four : x % 8 ≠ 4) : 8 ≤ x := by
  by_contra! low
  interval_cases x <;> omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.Erdos1052FermatBranch in
private theorem fermat_cofactor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rem : padicValNat 2 n % 128 = 64)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) :
    67280421310721^8 ∣ n := by
  have v := Nat.factorization_def n Nat.prime_two
  have even : 2∣n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  have qn : 67280421310721 ∣ n :=
    oddPrimeFromPower h Nat.prime_two even cofactor_prime (by decide)
      (fromResidue (d:=64) (by simpa [v] using rem) (by decide))
  have blocked (p d : ℕ) (pr : p.Prime) (ne : p≠2) (forbidden : ¬p∣n)
      (divides : p ∣ 67280421310721^d+1) :
      n.factorization 67280421310721 % (2*d) ≠ d :=
    fun r => forbidden (oddPrimeFromPower h cofactor_prime qn pr ne (fromResidue r divides))
  have no (p) (pr : p.Prime) (lt : p<2100)
      (away : p∉({2,3,5,7,19,31,223,607}:Finset ℕ)) : ¬p∣n := by
    intro hd
    exact away (by simpa only [Finset.mem_insert,Finset.mem_singleton] using small p pr hd lt)
  have h1 := blocked 109 1 (by decide) (by decide) (no 109 (by decide) (by decide) (by decide)) (by decide)
  have h2 := blocked 13 2 (by decide) (by decide) (no 13 (by decide) (by decide) (by decide)) (by decide)
  have h4 := blocked 17 4 (by decide) (by decide) (no 17 (by decide) (by decide) (by decide)) (by decide)
  have positive := cofactor_prime.factorization_pos_of_dvd h.2.ne' qn
  exact (cofactor_prime.pow_dvd_iff_le_factorization h.2.ne').mpr (at_least_eight positive h1 h2 h4)

/-- A single natural number bounds the values of a function on a finite interval. -/
private theorem bound_interval (f : ℕ → ℕ) (N : ℕ) : ∃ B, ∀ r ≤ N, f r ≤ B := by
  exact ⟨(Finset.range (N+1)).sup f, fun r hr =>
    Finset.le_sup (f:=f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro small ⟨B,large⟩
  let eligible := fun r : ℕ => 2626 ≤ r ∧ r ≤ 490000 ∧ r.Prime ∧ r≠137089
  let bound := fun r : ℕ => if hr : eligible r then (small r hr).choose else 0
  obtain ⟨A,dom⟩ := bound_interval bound 490000
  refine ⟨max A B,?_⟩
  intro n h ns S mem bounds upper h4 h3 h5 h7 h19 cond h16 h64 h31 sel h223 h607 hm thick card rem no rep t4 t8 t32 t256
  have cofactor := fermat_cofactor h rem sel
  by_cases hi : 18 ≤ S.card
  · obtain ⟨v3967,conflict,sieve⟩ := classify h mem bounds upper hi hm h3 h5 h7 h19 h31 h223 h607 sel
    exact (large n h ns S mem bounds upper h3 h5 h7 h19 cond h31 h223 h607 thick hi (count_ceiling (fun z hz => (bounds z hz).2) upper thick) rem no rep cofactor
      t4 t8 t32 t256 v3967 conflict sieve).trans (le_max_right ..)
  · have fixed : 137089 ∈ S := (mem _).mpr ⟨by norm_num,by decide,rep⟩
    have low (p) (hp : p∈S) : p.Prime ∧ 2626 ≤ p := by
      have lower := single_card_bound hp (fun z hz => (bounds z hz).2) upper
      exact ⟨((mem p).mp hp).1,by clear * - lower card; omega⟩
    have seventeen : S.card ≤ 17 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)
    obtain ⟨r,rm,rs⟩ := small_companion fixed seventeen low thick
    have big : 67280421310721 ∈ S := (mem _).mpr ⟨cofactor_prime,by decide,(pow_dvd_pow 67280421310721 (by decide : 2 ≤ 8)).trans cofactor⟩
    have lo := rm.2.1
    have ne := rm.2.2.2
    have three : 3 ≤ S.card := by
      have sub : ({r,137089,67280421310721}:Finset ℕ) ⊆ S := by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro rs (And.intro fixed big)
      have size : ({r,137089,67280421310721}:Finset ℕ).card=3 := by
        simp [ne,show r≠67280421310721 by clear * - lo; omega]
      exact size ▸ Finset.card_le_card sub
    have claim := (small r rm).choose_spec n h ns S mem bounds upper h4 h3 h5 h7 h19 cond h16 h64 h31 sel h223 h607
      hm thick three seventeen rs rem no rep cofactor t4 t8 t32 t256
    have good : eligible r := rm
    have bc : padicValNat 2 n ≤ bound r := by
      dsimp only [bound]
      rw [dif_pos good]
      exact claim
    exact bc.trans ((dom r lo).trans (le_max_left ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
