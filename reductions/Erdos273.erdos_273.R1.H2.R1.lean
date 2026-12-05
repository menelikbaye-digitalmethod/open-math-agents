import OMAReductions.R_Erdos273_erdos_273_R1

/-!
# Reducing the overlap between two covers for Erdős problem 273

Credit: @William7743
Source: https://www.erdosproblems.com/273

Splitting by parity turns a cover with distinct shifted-prime moduli into
two covers using disjoint sets of half-moduli (see the parity section of
https://github.com/idealombrer/erdos-273-covering-pm1). The explicit half-covers below use periods 1260 and 360 and share eight moduli.
Improving every positive overlap up to eight is equivalent to existence.
Independently, moduli outside the even 5-smooth family must contribute more
than 1/16 of the reciprocal sum in every solution.
-/

namespace OMA.R_Erdos273_erdos_273_R1_H2_R1

/-- Two disjoint sets of half-moduli give a cover of both parity classes. -/
private theorem combine_halves :
    let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
    ∀ s t : Finset ℕ, C s → C t → Disjoint s t → OMA.R_Erdos273_erdos_273_R1.H2 := by
  classical
  intro C s t hs ht disj
  obtain ⟨ps,a,hsa⟩ := hs
  obtain ⟨pt,b,htb⟩ := ht
  let P := (s ∪ t).image (fun d : ℕ => 2*d+1)
  let R (p : ℕ) := if (p-1)/2 ∈ s then 2*a ((p-1)/2) else 2*b ((p-1)/2)+1
  refine ⟨P,R,?_,?_,?_⟩
  · obtain ⟨d,hd,_⟩ := hsa 0
    exact ⟨_,Finset.mem_image.mpr ⟨d,Finset.mem_union_left _ hd,rfl⟩⟩
  · intro p hp
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    have bound : 2 ≤ d ∧ (2*d+1).Prime := (Finset.mem_union.mp hd).elim (ps d) (pt d)
    exact ⟨bound.2,by omega⟩
  · intro n _
    by_cases e : n%2=0
    · obtain ⟨d,hd,matchd⟩ := hsa (n/2)
      refine ⟨2*d+1,Finset.mem_image.mpr ⟨d,Finset.mem_union_left _ hd,rfl⟩,?_⟩
      have half : 2*d/2=d := by omega
      simp only [R,half,if_pos hd,Nat.add_sub_cancel]
      exact (show 2*(n/2) = n by omega) ▸ matchd.mul_left' 2
    · obtain ⟨d,hd,matchd⟩ := htb (n/2)
      have ds := fun x : d ∈ s => Finset.disjoint_left.mp disj x hd
      refine ⟨2*d+1,Finset.mem_image.mpr ⟨d,Finset.mem_union_right _ hd,rfl⟩,?_⟩
      have half : 2*d/2=d := by omega
      simp only [R,half,if_neg ds,Nat.add_sub_cancel]
      exact (show 2*(n/2)+1 = n by omega) ▸ (matchd.mul_left' 2).add_right 1

/-- Initial half-covers with a bounded number of common moduli. -/
def H1 : Prop :=
  let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
  ∃ s t : Finset ℕ, C s ∧ C t ∧ (s ∩ t).card ≤ 8

/-- Decrease the positive number of shared moduli; either half-cover and
all its residues may change at each step. -/
def H2 : Prop :=
  let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
  ∀ s t : Finset ℕ, C s → C t → 0 < (s ∩ t).card → (s ∩ t).card ≤ 8 →
    ∃ u v : Finset ℕ, C u ∧ C v ∧ (u ∩ v).card < (s ∩ t).card

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R1.H2 := by
  classical
  intro seed improve
  obtain ⟨s,t,hs,ht,hst⟩ := seed
  let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
  let score (k : ℕ) := ∃ s t : Finset ℕ, C s ∧ C t ∧ (s ∩ t).card = k
  have feasible : ∃ k, score k := ⟨_,s,t,hs,ht,rfl⟩
  obtain ⟨u,v,hu,hv,hmin⟩ := Nat.find_spec feasible
  have le := Nat.find_min' feasible (show score ((s ∩ t).card) from ⟨s,t,hs,ht,rfl⟩)
  by_cases zero : (u ∩ v).card = 0
  · exact combine_halves u v hu hv (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp zero))
  · obtain ⟨u',v',hu',hv',hlt⟩ := improve u v hu hv (by omega) (by omega)
    have lb := Nat.find_min' feasible (show score ((u' ∩ v').card) from ⟨u',v',hu',hv',rfl⟩)
    omega

private theorem geom_bound (q : ℚ) (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ i) ≤ 1 / (1 - q) := by
  have h : (1 - q) * (∑ i ∈ Finset.range n, q ^ i) + q ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, mul_add (1 - q) (∑ i ∈ Finset.range n, q ^ i) (q ^ n),
        show (1 - q) * q ^ n + q ^ n * q = q ^ n by ring]
  apply (le_div_iff₀ (sub_pos.mpr hq')).2
  rw [mul_comm]
  linarith only [h, pow_nonneg hq n]

/-- The total reciprocal weight of a finite set of even `{2, 3, 5}`-smooth numbers. -/
theorem reciprocal_sum_le (S : Finset ℕ)
    (hS : ∀ m ∈ S, ∃ a b c : ℕ, m = 2 ^ (a + 1) * 3 ^ b * 5 ^ c) :
    (∑ m ∈ S, (1 : ℚ) / (m : ℚ)) ≤ 15 / 8 := by
  classical
  have hex : ∀ m : ℕ, ∃ a b c : ℕ, m ∈ S → m = 2 ^ (a + 1) * 3 ^ b * 5 ^ c := by
    intro m
    by_cases hm : m ∈ S
    · obtain ⟨a, b, c, h⟩ := hS m hm
      exact ⟨a, b, c, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hm h).elim⟩
  choose a b c habc using hex
  let A := Finset.range (S.sup a + 1)
  let B := Finset.range (S.sup b + 1)
  let C := Finset.range (S.sup c + 1)
  let box := A ×ˢ (B ×ˢ C)
  let f (t : ℕ × ℕ × ℕ) : ℕ := 2 ^ (t.1 + 1) * 3 ^ t.2.1 * 5 ^ t.2.2
  let e (m : ℕ) : ℕ × ℕ × ℕ := (a m, b m, c m)
  have hmap : ∀ m ∈ S, e m ∈ box := by
    intro m hm
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm)),
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm)),
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm))⟩⟩
  have hA : (∑ i ∈ A, (1 / 2 : ℚ) ^ i) ≤ 2 := by
    convert geom_bound (1 / 2) (by norm_num) (by norm_num) (S.sup a + 1) using 1
    norm_num
  have hB : (∑ j ∈ B, (1 / 3 : ℚ) ^ j) ≤ 3 / 2 := by
    convert geom_bound (1 / 3) (by norm_num) (by norm_num) (S.sup b + 1) using 1
    norm_num
  have hC : (∑ k ∈ C, (1 / 5 : ℚ) ^ k) ≤ 5 / 4 := by
    convert geom_bound (1 / 5) (by norm_num) (by norm_num) (S.sup c + 1) using 1
    norm_num
  calc
    (∑ m ∈ S, (1 : ℚ) / (m : ℚ))
        = ∑ t ∈ S.image e, (1 : ℚ) / (f t : ℚ) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro m hm
        rw [show f (e m) = m from (habc m hm).symm]
      · intro m hm n hn he
        have hf : f (e m) = f (e n) := congrArg f he
        simpa only [show f (e m) = m from (habc m hm).symm,
          show f (e n) = n from (habc n hn).symm] using hf
    _ ≤ ∑ t ∈ box, (1 : ℚ) / (f t : ℚ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        exact hmap m hm
      · intros
        positivity
    _ = (1 / 2 : ℚ) * (∑ i ∈ A, (1 / 2 : ℚ) ^ i) *
        ((∑ j ∈ B, (1 / 3 : ℚ) ^ j) * (∑ k ∈ C, (1 / 5 : ℚ) ^ k)) := by
      simp only [box, Finset.sum_product, f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        one_div, mul_inv, inv_pow, pow_succ]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ _ := by
      have hAB := mul_le_mul_of_nonneg_left hA (show (0 : ℚ) ≤ 1 / 2 by norm_num)
      have hBC := mul_le_mul hB hC
        (show 0 ≤ ∑ k ∈ C, (1 / 5 : ℚ) ^ k by positivity) (by norm_num)
      have hb := mul_le_mul hAB hBC
        (show 0 ≤ (∑ j ∈ B, (1 / 3 : ℚ) ^ j) * (∑ k ∈ C, (1 / 5 : ℚ) ^ k)
          by positivity) (by norm_num)
      norm_num at hb ⊢
      exact hb

/-- A cover of one full period by residue classes has reciprocal sum at least one. -/
theorem reciprocal_budget (P : Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ p ∈ P, 1 < p)
    (cover : ∀ n : ℕ, n < P.lcm (fun p => p - 1) →
      ∃ p ∈ P, n % (p - 1) = a p % (p - 1)) :
    (1 : ℚ) ≤ ∑ p ∈ P, 1 / ((p - 1 : ℕ) : ℚ) := by
  let d : ℕ → ℕ := fun p => p - 1
  let L := P.lcm d
  have hd : ∀ p ∈ P, 0 < d p := fun p h => Nat.sub_pos_of_lt (hp p h)
  have hL : 0 < L := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun p h => (hd p h).ne')
  have hmul : ∀ p ∈ P, L / d p * d p = L := fun p h =>
    Nat.div_mul_cancel (Finset.dvd_lcm h)
  let hits (p : ℕ) := (Finset.range L).filter fun n => n % d p = a p % d p
  have hunion : Finset.range L ⊆ P.biUnion hits := by
    intro n hn
    obtain ⟨p, hpP, hmatch⟩ := cover n (Finset.mem_range.mp hn)
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hn, hmatch⟩⟩
  have hhit : ∀ p ∈ P, (hits p).card ≤ L / d p := by
    intro p hpP
    rw [← Finset.card_range (L / d p)]
    apply Finset.card_le_card_of_injOn (fun n => n / d p)
    · intro n hn
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul (hd p hpP)).mpr (by rwa [hmul p hpP])
    · intro m hm n hn hdiv
      change m / d p = n / d p at hdiv
      have hm' := (Finset.mem_filter.mp hm).2
      have hn' := (Finset.mem_filter.mp hn).2
      calc
        m = m % d p + d p * (m / d p) := (Nat.mod_add_div m (d p)).symm
        _ = n % d p + d p * (n / d p) := by rw [hm', hn', hdiv]
        _ = n := Nat.mod_add_div n (d p)
  have hcount : L ≤ ∑ p ∈ P, L / d p := calc
    L = (Finset.range L).card := (Finset.card_range L).symm
    _ ≤ (P.biUnion hits).card := Finset.card_le_card hunion
    _ ≤ ∑ p ∈ P, (hits p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, L / d p := Finset.sum_le_sum hhit
  have hcountQ : (L : ℚ) ≤ ∑ p ∈ P, ((L / d p : ℕ) : ℚ) := by exact_mod_cast hcount
  have hquot : ∀ p ∈ P, ((L / d p : ℕ) : ℚ) = (L : ℚ) * (1 / (d p : ℚ)) := by
    intro p hpP
    have hdQ : (d p : ℚ) ≠ 0 := by exact_mod_cast (hd p hpP).ne'
    rw [mul_one_div, eq_div_iff hdQ]
    exact_mod_cast hmul p hpP
  rw [Finset.sum_congr rfl hquot, ← Finset.mul_sum] at hcountQ
  have hLQ : 0 < (L : ℚ) := by exact_mod_cast hL
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hcountQ) hLQ

set_option maxRecDepth 4096 in
/-- Sieve the even 5-smooth integers by removing an explicit finite box of
inadmissible shifted primes. The bound holds for arbitrarily large exponents. -/
theorem smooth_shifted_mass (S : Finset ℕ) (ok : ∀ m ∈ S, 4 ≤ m ∧ (m+1).Prime ∧
        ∃ a b c : ℕ, m = 2^(a+1)*3^b*5^c) :
    (∑ m ∈ S, (1:ℚ)/(m:ℚ)) < 15/16 := by
  let E : Finset ℕ := [2, 8, 20, 24, 32, 48, 50, 54, 64, 80, 90, 120,
    128, 144, 160, 200, 216, 288, 300, 320, 324, 360, 384, 450,
    480, 500, 512, 648, 720, 800, 864, 900, 960, 972, 1000, 1024,
    1080, 1250, 1280, 1350, 1440, 1500, 1536, 1728, 1920, 1944, 2000, 2048,
    2304, 2400, 2430, 2500, 2560, 2700, 2880, 3072, 3200, 3240, 3600, 3750,
    3840, 4096, 4320, 4374, 4500, 4608, 5000, 5120, 5184, 5400, 5760, 5832,
    6000, 6144].toFinset
  have mass : (15/16 : ℚ) < ∑ m ∈ E, (1:ℚ)/(m:ℚ) := by unfold E; decide +kernel
  have sieve : ∀ m ∈ E, (m = 2 ∨ ¬ (m+1).Prime) ∧
      m = 2^(m.factorization 2-1+1) * 3^(m.factorization 3) * 5^(m.factorization 5) := by
    unfold E
    decide +kernel
  have disj : Disjoint S E := by
    refine Finset.disjoint_left.mpr ?_
    intro m hs he
    have good := ok m hs
    rcases (sieve m he).1 with h | h
    · omega
    · exact h good.2.1
  have allok : ∀ m ∈ S ∪ E, ∃ a b c : ℕ, m = 2^(a+1)*3^b*5^c := by
    intro m hm
    rcases Finset.mem_union.mp hm with good | ex
    · exact (ok m good).2.2
    · exact ⟨_,_,_,(sieve m ex).2⟩
  have large := reciprocal_sum_le _ allok
  rw [Finset.sum_union disj] at large
  linarith

open scoped Classical in
/-- More than 1/16 of the reciprocal mass of any putative cover must come
from moduli outside the even 5-smooth family. -/
theorem rough_mass_of_cover (P : Finset ℕ) (a : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (cover : ∀ n : ℕ, n < P.lcm (fun p => p-1) → ∃ p ∈ P, n % (p-1) = a p % (p-1)) :
    let smooth (p : ℕ) := ∃ i j k : ℕ, p-1 = 2^(i+1)*3^j*5^k
    (1/16 : ℚ) < ∑ p ∈ P with ¬ smooth p, (1:ℚ)/((p-1:ℕ):ℚ) := by
  classical
  intro smooth
  let A := P.filter smooth
  let S := A.image (fun p => p-1)
  have ok : ∀ m ∈ S, 4 ≤ m ∧ (m+1).Prime ∧ ∃ i j k : ℕ, m = 2^(i+1)*3^j*5^k := by
    intro m hm
    obtain ⟨p,hpA,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hP,sm⟩ := Finset.mem_filter.mp hpA
    have prime := hp p hP
    exact ⟨by omega, (show p-1+1=p by omega) ▸ prime.1, sm⟩
  have low := smooth_shifted_mass S ok
  dsimp only [S] at low
  rw [Finset.sum_image] at low
  · have all := reciprocal_budget P a (fun p h => by have := (hp p h).2; omega) cover
    have split := Finset.sum_filter_add_sum_filter_not P smooth
      (fun p => (1:ℚ)/((p-1:ℕ):ℚ))
    change (∑ p ∈ P.filter smooth, (1:ℚ)/((p-1:ℕ):ℚ)) < 15/16 at low
    linarith
  · intro p hpA q hqA eqn
    have p5 := (hp p (Finset.mem_filter.mp hpA).1).2
    have q5 := (hp q (Finset.mem_filter.mp hqA).1).2
    dsimp at eqn
    omega

/-- A cover by shifted primes gives disjoint covers of the even and odd positions. -/
theorem extract_halves (parent : OMA.R_Erdos273_erdos_273_R1.H2) :
    let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
      ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]
    ∃ s t : Finset ℕ, C s ∧ C t ∧ Disjoint s t := by
  classical
  intro C
  obtain ⟨P, a, _, primes, cover⟩ := parent
  let half (p : ℕ) := (p - 1) / 2
  let L := P.lcm (fun p => p - 1)
  have hL : 0 < L := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun p hp => by
      have := (primes p hp).2
      omega)
  have hprime (p : ℕ) (hp : p ∈ P) : 2 * half p + 1 = p := by
    obtain ⟨prime, bound⟩ := primes p hp
    rcases prime.eq_two_or_odd with h | h
    · omega
    · dsimp [half]
      omega
  have hcover (n : ℕ) : ∃ p ∈ P, n ≡ a p [MOD p - 1] := by
    obtain ⟨p, hp, h⟩ := cover (n % L) (Nat.mod_lt n hL)
    have dvd : p - 1 ∣ L := Finset.dvd_lcm hp
    exact ⟨p, hp, ((Nat.mod_modEq n L).of_dvd dvd).symm.trans h⟩
  let halves (b : ℕ) := (P.filter (fun p => a p % 2 = b)).image half
  have hhalves (b : ℕ) (hb : b < 2) : C (halves b) := by
    refine ⟨?_, fun d => a (2 * d + 1) / 2, ?_⟩
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      have hpP := (Finset.mem_filter.mp hp).1
      have hph := hprime p hpP
      obtain ⟨prime, bound⟩ := primes p hpP
      exact ⟨by omega, hph.symm ▸ prime⟩
    · intro n
      obtain ⟨p, hp, h⟩ := hcover (2 * n + b)
      have hph := hprime p hp
      rw [show p - 1 = 2 * half p by omega] at h
      have hparity := h.of_dvd (dvd_mul_right 2 (half p))
      change (2 * n + b) % 2 = a p % 2 at hparity
      have hab : a p % 2 = b := by omega
      refine ⟨half p, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hab⟩, rfl⟩, ?_⟩
      change (2 * n + b) % (2 * half p) = a p % (2 * half p) at h
      have hdiv := congrArg (fun x : ℕ => x / 2) h
      simp only [Nat.mod_mul_right_div_self] at hdiv
      change n % half p = a (2 * half p + 1) / 2 % half p
      rw [hph]
      simpa only [show (2 * n + b) / 2 = n by omega] using hdiv
  refine ⟨halves 0, halves 1, hhalves 0 (by decide), hhalves 1 (by decide), ?_⟩
  apply Finset.disjoint_left.mpr
  intro d hzero hone
  obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp hzero
  obtain ⟨q, hq, hqd⟩ := Finset.mem_image.mp hone
  obtain ⟨hpP, hz⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, ho⟩ := Finset.mem_filter.mp hq
  have hph := hprime p hpP
  have hqh := hprime q hqP
  have hpq : p = q := by omega
  rw [hpq] at hz
  omega

/-- An actual cover can always eliminate all remaining conflicts at once. -/
theorem improve_of_cover (parent : OMA.R_Erdos273_erdos_273_R1.H2) : H2 := by
  intro s t _ _ pos _
  obtain ⟨u,v,hu,hv,disj⟩ := extract_halves parent
  exact ⟨u,v,hu,hv,by simpa [Finset.disjoint_iff_inter_eq_empty.mp disj] using pos⟩

private theorem periodic_half (s : Finset ℕ) (a : ℕ → ℕ) (L : ℕ) (hL : 0 < L)
    (primes : ∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime)
    (divides : ∀ d ∈ s, d ∣ L)
    (test : ∀ i : Fin L, ∃ d ∈ s, i.val % d = a d % d) :
    (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧
      ∃ r : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ r d [MOD d] := by
  refine ⟨primes,a,?_⟩
  intro n
  obtain ⟨d,hd,h⟩ := test ⟨n%L,Nat.mod_lt _ hL⟩
  exact ⟨d,hd,by simpa only [Nat.ModEq, Nat.mod_mod_of_dvd _ (divides d hd)] using h⟩

set_option maxRecDepth 4096 in
/-- Two half-covers with eight shared moduli. -/
theorem initial_pair : H1 := by
  let s : Finset ℕ := {2,3,5,6,9,14,15,18,21,30,35,63,90,105,140,315,1260}
  let a : ℕ → ℕ := fun d => match d with
    | 6 => 5
    | 9 => 1
    | 14 => 13
    | 15 => 4
    | 18 => 7
    | 21 => 10
    | 30 => 1
    | 35 => 28
    | 63 => 58
    | 90 => 67
    | 105 => 103
    | 140 => 113
    | 315 => 193
    | 1260 => 463
    | _ => 0
  let t : Finset ℕ := {2,3,6,8,9,15,18,20,30,36,90,120}
  let b : ℕ → ℕ := fun d => match d with
    | 6 => 5
    | 8 => 3
    | 9 => 7
    | 15 => 4
    | 18 => 1
    | 20 => 7
    | 30 => 1
    | 36 => 13
    | 90 => 13
    | 120 => 55
    | _ => 0
  refine ⟨s,t,periodic_half s a 1260 (by decide) ?_ ?_ ?_,
    periodic_half t b 360 (by decide) ?_ ?_ ?_,?_⟩
  all_goals dsimp only [s,t,a,b]; decide +kernel

theorem cover_iff_improvement : OMA.R_Erdos273_erdos_273_R1.H2 ↔ H2 :=
  ⟨improve_of_cover, main initial_pair⟩

end OMA.R_Erdos273_erdos_273_R1_H2_R1
