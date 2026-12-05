import OMAStatements.S_oeis_a085135

namespace ScoutA085135

/-- The possible squarefree factors of a 7-smooth number are distinguished at
a nonzero terminal digit by squares modulo 64 and 25. -/
lemma squareclass_table :
    ∀ s ∈ (8 : ℕ).primesBelow.powerset, ∀ b : Fin 10,
      (∃ r : Fin 64, r.val ^ 2 * s.prod id ≡ b.val [MOD 64]) →
      (∃ r : Fin 25, r.val ^ 2 * s.prod id ≡ b.val [MOD 25]) →
      (Nat.sqrt (b.val * s.prod id)) ^ 2 = b.val * s.prod id := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in
  decide +kernel

lemma square_of_long_gap {x b g : ℕ} (hb : b ≤ 9) (hg : 6 ≤ g)
    (hs : ∀ p, p.Prime → p ∣ x → p ≤ 7) (hx : x ≡ b [MOD 10^g]) :
    ∃ y : ℕ, y ^ 2 = b*x := by
  have hsm : x ∈ (8:ℕ).smoothNumbers :=
    Nat.mem_smoothNumbers'.mpr fun p hp hpx => Nat.lt_succ_of_le (hs p hp hpx)
  obtain ⟨s, hss, m, hxm⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hsm
  have aux (k : ℕ) (hk : k ∣ 10^6) (hkpos : 0 < k) :
      ∃ r : Fin k, r.val^2*s.prod id ≡ b [MOD k] := by
    refine ⟨⟨m%k, Nat.mod_lt _ hkpos⟩, ?_⟩
    exact (((Nat.mod_modEq m k).pow 2).mul (Nat.ModEq.refl _)).trans
      (hxm ▸ Nat.ModEq.of_dvd (dvd_trans hk (pow_dvd_pow 10 hg)) hx)
  have he := squareclass_table s hss ⟨b, by omega⟩ (aux 64 (by decide) (by decide))
      (aux 25 (by decide) (by decide))
  change (Nat.sqrt (b*s.prod id))^2 = b*s.prod id at he
  refine ⟨m * Nat.sqrt (b*s.prod id), ?_⟩
  rw [mul_pow, he, hxm]
  ring

/-- In the two neighboring factors of the difference of squares, at most one
can contain 25 since both would force 25 to divide 2b. -/
lemma five_power_bound {b y g : ℕ} (hb0 : 0 < b) (hb : b ≤ 9) (hy : b < y)
    (hprod : 5^g ∣ (y-b)*(y+b)) : 5^(g-1) ≤ y+b := by
  have prime : Nat.Prime 5 := by decide
  have hlo : y-b ≠ 0 := by omega
  have hhi : y+b ≠ 0 := by omega
  have sumval := (prime.pow_dvd_iff_le_factorization (mul_ne_zero hlo hhi)).mp hprod
  rw [Nat.factorization_mul hlo hhi, Finsupp.add_apply] at sumval
  have hmin : (y-b).factorization 5 ≤ 1 ∨ (y+b).factorization 5 ≤ 1 := by
    by_contra! hh
    have dl : 25 ∣ y-b :=
      (prime.pow_dvd_iff_le_factorization (k:=2) hlo).mpr (by omega)
    have dr : 25 ∣ y+b :=
      (prime.pow_dvd_iff_le_factorization (k:=2) hhi).mpr (by omega)
    have hh' := Nat.dvd_sub dr dl
    rw [show y+b-(y-b)=2*b by omega] at hh'
    have := Nat.le_of_dvd (by omega : 0<2*b) hh'
    omega
  rcases hmin with h | h
  · exact Nat.le_of_dvd (by omega) ((prime.pow_dvd_iff_le_factorization hhi).mpr (by omega))
  · have hl : 5^(g-1) ≤ y-b :=
      Nat.le_of_dvd (by omega) ((prime.pow_dvd_iff_le_factorization hlo).mpr (by omega))
    omega

lemma long_gap_bound {x b g : ℕ} (hb0 : 0 < b) (hb : b ≤ 9) (hbx : b < x)
    (hs : ∀ p, p.Prime → p ∣ x → p ≤ 7) (hx : x ≡ b [MOD 10^g]) :
    25^g ≤ 10000000*x := by
  by_cases hg : 6 ≤ g
  · obtain ⟨y,hy⟩ := square_of_long_gap hb hg hs hx
    have hby : b<y := by
      by_contra! hn
      have hl := Nat.pow_le_pow_left hn 2
      nlinarith [Nat.mul_lt_mul_of_pos_left hbx hb0]
    have hn : (y-b)*(y+b) = b*(x-b) := by
      zify [hby.le, hbx.le] at *
      nlinarith
    have hd : 5^g ∣ x-b :=
      (Nat.modEq_iff_dvd' hbx.le).mp (hx.symm.of_dvd (pow_dvd_pow_of_dvd (by decide : 5∣10) g))
    have hf := five_power_bound hb0 hb hby (hn ▸ dvd_mul_of_dvd_right hd b)
    have hl : 5^g ≤ 10*y := by
      have hh : 5^g=5^(g-1)*5 := by
        conv_lhs => rw [show g=g-1+1 by omega, pow_succ]
      omega
    have hh := Nat.pow_le_pow_left hl 2
    have he : 25^g = (5^g)^2 := by
      change (5^2)^g = (5^g)^2
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 g]
    rw [he]
    nlinarith [Nat.mul_le_mul_right x hb]
  · have h1 : 25^g ≤ 25^5 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h1
    omega

lemma gap_lengths {x b g ell : ℕ} (hb0 : 0 < b) (hb : b ≤ 9) (hbx : b < x)
    (hs : ∀ p, p.Prime → p ∣ x → p ≤ 7) (hx : x ≡ b [MOD 10^g])
    (hlen : x < 10^ell) : 4*g ≤ 3*ell+21 := by
  apply (Nat.pow_le_pow_iff_right (a:=10) (by decide)).mp
  calc
    10^(4*g) = (10^4)^g := pow_mul _ _ _
    _ ≤ ((25:ℕ)^3)^g := Nat.pow_le_pow_left (by decide) g
    _ = (25^g)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 g]
    _ ≤ (10000000*x)^3 := Nat.pow_le_pow_left (long_gap_bound hb0 hb hbx hs hx) 3
    _ ≤ (10000000*10^ell)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hlen.le) 3
    _ = (10^(7+ell))^3 := by rw [pow_add]; norm_num
    _ = 10^(3*ell+21) := by rw [← pow_mul]; congr 1; omega

end ScoutA085135

namespace RotationGcd

/-- The whole prime-power part at 2, 3, 5 or 7 of the rotation modulus. -/
lemma smoothPrimePart {p L : ℕ} (hp : p ∈ ({2,3,5,7} : Finset ℕ)) (hL : 0 < L) :
    p ^ padicValNat p (10 ^ L - 1) ≤ 9 * L := by
  have divbound (q : ℕ) : q ^ padicValNat q L ≤ L :=
    Nat.le_of_dvd hL pow_padicValNat_dvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have hp10 (q : ℕ) (hq : q ∣ 10) (hq1 : 1 < q) : ¬ q ∣ 10 ^ L - 1 := by
    have h1 : q ∣ 10 ^ L := hq.trans (dvd_pow_self 10 hL.ne')
    have h2 : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
    intro h
    have h3 : q ∣ 10 ^ L - (10 ^ L - 1) := Nat.dvd_sub h1 h
    have : 10 ^ L - (10 ^ L - 1) = 1 := by omega
    rw [this] at h3
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq1) h3
  have concrete {p x k : ℕ} (hp : p ≠ 1) (hx : x ≠ 0) (lo : p^k ∣ x) (hi : ¬ p^(k+1) ∣ x) : padicValNat p x = k := by
    have h1 := (padicValNat_dvd_iff_le_of_ne_one hp hx).mp lo
    have h2 := mt (padicValNat_dvd_iff_le_of_ne_one hp hx).mpr hi
    omega
  rcases hp with rfl | rfl | rfl | rfl
  · rw [padicValNat.eq_zero_of_not_dvd (hp10 2 (by decide) (by decide))]
    simp; omega
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have H := padicValNat.pow_sub_pow (p := 3) (x := 10) (y := 1)
      (by decide) (by decide) (by decide) (by decide) hL.ne'
    simp only [one_pow] at H
    rw [H, pow_add, show padicValNat 3 (10 - 1) = 2 by exact concrete (by decide) (by decide) (by decide) (by decide)]
    exact Nat.mul_le_mul_left 9 (divbound 3)
  · rw [padicValNat.eq_zero_of_not_dvd (hp10 5 (by decide) (by decide))]
    simp; omega
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have H := padicValNat.pow_sub_pow (p := 7) (x := 10^6) (y := 1)
      (by decide) (by decide) (by decide) (by decide) hL.ne'
    simp only [one_pow] at H
    have hm : 0 < (10^6)^L - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hL.ne')
    have divides : 10^L - 1 ∣ (10^6)^L - 1 := by
      rw [← pow_mul, Nat.mul_comm 6 L, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    have le := (padicValNat_dvd_iff_le_of_ne_one (p := 7) (by decide) hm.ne').mp
      (pow_padicValNat_dvd.trans divides)
    calc
      7 ^ padicValNat 7 (10^L - 1) ≤ 7 ^ padicValNat 7 ((10^6)^L-1) :=
        Nat.pow_le_pow_right (by decide) le
      _ = 7 * 7 ^ padicValNat 7 L := by rw [H, pow_add, show padicValNat 7 (10^6 - 1) = 1 from concrete (by decide) (by decide) (by decide) (by decide)]; simp
      _ ≤ 9 * L := by have := divbound 7; omega

/-- Splitting a digit list at any position, a common divisor of the two rotations
divides the moved block times the fixed rotation modulus. Lists are little-endian. -/
lemma block_gcd (lo hi : List ℕ) :
    (Nat.ofDigits 10 (lo ++ hi)).gcd (Nat.ofDigits 10 (hi ++ lo)) ∣
      Nat.ofDigits 10 hi * (10 ^ (lo.length + hi.length) - 1) := by
  let A := Nat.ofDigits 10 (lo ++ hi)
  let B := Nat.ofDigits 10 (hi ++ lo)
  change Nat.gcd A B ∣ _
  have h1 : Nat.gcd A B ∣ A * 10^hi.length :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _
  have h2 := Nat.dvd_sub h1 (Nat.gcd_dvd_right A B)
  have id : A * 10^hi.length - B =
      Nat.ofDigits 10 hi * (10^(lo.length+hi.length)-1) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [A,B]
    rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.mul_sub]
    have hp : 1 ≤ 10^(lo.length+hi.length) := Nat.pow_pos (by decide)
    have hc := Nat.le_mul_of_pos_right (Nat.ofDigits 10 hi) hp
    rw [mul_one, pow_add] at *
    zify [hc]
    ring
  rwa [id] at h2

end RotationGcd

namespace A85

def part (p n : ℕ) : ℕ := p ^ padicValNat p n

lemma smooth_eq_parts {n : ℕ} (hs : OMA.S_oeis_a085135.Is7Smooth n) :
    n = part 2 n * part 5 n * part 3 n * part 7 n := by
  have hset : n.primeFactors ⊆ ({2,5,3,7} : Finset ℕ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle := hs.2 p hpr (Nat.dvd_of_mem_primeFactors hp)
    interval_cases p <;> first | decide | norm_num at hpr
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hs.1.ne'
    _ = ∏ p ∈ ({2,5,3,7} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hset fun p _ hp => ?_
      have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h0]
    _ = _ := by
      norm_num [part, Nat.factorization_def, Nat.prime_two, Nat.prime_three]
      ring

lemma common_part {p a b c L : ℕ} (hp : p ∈ ({2,3,5,7} : Finset ℕ))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hd : a.gcd b ∣ c * (10^L-1)) :
    min (part p a) (part p b) ≤ c * (9*L) := by
  have hpr : p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have : Fact p.Prime := ⟨hpr⟩
  have hM : 0 < 10^L - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hL.ne')
  let k := min (padicValNat p a) (padicValNat p b)
  have hd1 : p^k ∣ a := (padicValNat_dvd_iff_le_of_ne_one hpr.ne_one ha.ne').mpr (min_le_left _ _)
  have hd2 : p^k ∣ b := (padicValNat_dvd_iff_le_of_ne_one hpr.ne_one hb.ne').mpr (min_le_right _ _)
  have he := (padicValNat_dvd_iff_le_of_ne_one hpr.ne_one (Nat.mul_pos hc hM).ne').mp
    ((Nat.dvd_gcd hd1 hd2).trans hd)
  calc
    min (part p a) (part p b) = p^k := by
      dsimp [part, k]
      rcases le_total (padicValNat p a) (padicValNat p b) with h | h
      · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hpr.pos h)]
      · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hpr.pos h)]
    _ ≤ p ^ padicValNat p (c*(10^L-1)) := Nat.pow_le_pow_right hpr.pos he
    _ = p ^ padicValNat p c * p ^ padicValNat p (10^L-1) := by
      rw [padicValNat.mul hc.ne' hM.ne', pow_add]
    _ ≤ c * (9*L) := Nat.mul_le_mul (Nat.le_of_dvd hc pow_padicValNat_dvd)
      (RotationGcd.smoothPrimePart hp hL)

/-- Upper bound for either terminal valuation after adding further nonzero digits. -/
def valBound : ℕ → ℕ
  | 0 => 3
  | r + 1 => 4 * (valBound r + 1)

lemma valBound_mono : Monotone valBound := by
  apply monotone_nat_of_le_succ
  intro r
  rw [valBound]
  omega

lemma valBound_digits {p b : ℕ} (hp : 2 ≤ p) (hdvd : p ∣ 10) (hb : 0 < b)
    (d : List ℕ) (hd : ∀ x ∈ b::d, x < 10) :
    padicValNat p (Nat.ofDigits 10 (b::d)) ≤ valBound (d.filter (· != 0)).length := by
  induction d using List.reverseRecOn with
  | nil =>
    have h := hd b (by simp)
    have hp4 : 16 ≤ p^4 := Nat.pow_le_pow_left hp 4
    have h1 : ¬ p^4 ∣ b := fun hh => by have := Nat.le_of_dvd hb hh; omega
    have h2 := mt ((padicValNat_dvd_iff_le_of_ne_one (by omega : p ≠ 1) hb.ne').mpr) h1
    simpa [valBound] using (show padicValNat p b ≤ 3 by omega)
  | append_singleton d a ih =>
    have d' : ∀ x ∈ b::d, x < 10 := fun x hx => hd x (List.mem_append_left [a] hx)
    have h := ih d'
    by_cases ha : a = 0
    · subst a
      change padicValNat p (Nat.ofDigits 10 ((b::d) ++ [0])) ≤ _
      rw [Nat.ofDigits_append_zero]
      simpa using h
    · let k := valBound (d.filter (· != 0)).length
      have hk : padicValNat p (Nat.ofDigits 10 (b::d)) ≤ k := h
      have hd' : ∀ x ∈ (b::d) ++ [a], x < 10 := hd
      have hn : 0 < Nat.ofDigits 10 (b::d) := by rw [Nat.ofDigits_cons]; omega
      have hn' : 0 < Nat.ofDigits 10 ((b::d) ++ [a]) := by
        rw [Nat.ofDigits_append]; omega
      have e : ((d ++ [a]).filter (· != 0)).length = (d.filter (· != 0)).length + 1 := by
        simp [ha]
      rw [e, valBound]
      change padicValNat p (Nat.ofDigits 10 ((b::d) ++ [a])) ≤ 4 * (k+1)
      by_cases hl : (b::d).length ≤ k
      · have p4 : 10 ≤ p^4 := (by decide : 10 ≤ 2^4).trans (Nat.pow_le_pow_left hp 4)
        apply (Nat.pow_le_pow_iff_right (by omega : 1<p)).mp
        calc
          p ^ padicValNat p _ ≤ Nat.ofDigits 10 ((b::d) ++ [a]) :=
            Nat.le_of_dvd hn' pow_padicValNat_dvd
          _ ≤ 10 ^ ((b::d) ++ [a]).length :=
            (Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hd').le
          _ ≤ 10 ^ (k+1) := Nat.pow_le_pow_right (by decide) (by simpa using hl)
          _ ≤ (p^4) ^ (k+1) := Nat.pow_le_pow_left p4 _
          _ = p^(4*(k+1)) := (pow_mul _ _ _).symm
      · have hsmall : ¬ p^(k+1) ∣ Nat.ofDigits 10 (b::d) :=
          mt (padicValNat_dvd_iff_le_of_ne_one (by omega : p ≠ 1) hn.ne').mp (by omega)
        have hten : p^(k+1) ∣ 10^(b::d).length :=
          (pow_dvd_pow_of_dvd hdvd (k+1)).trans (pow_dvd_pow 10 (by omega))
        have hbig : ¬ p^(k+1) ∣ Nat.ofDigits 10 ((b::d) ++ [a]) := by
          rw [Nat.ofDigits_append]
          exact fun hh => hsmall ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hten _)).mpr hh)
        have hle := mt (padicValNat_dvd_iff_le_of_ne_one (by omega : p ≠ 1) hn'.ne').mpr hbig
        omega

lemma sparse_parts_bound {b K : ℕ} {d : List ℕ} (hb : 0 < b) (hd : ∀ x ∈ b::d, x < 10)
    (hK : valBound (d.filter (· != 0)).length ≤ K) :
    part 2 (Nat.ofDigits 10 (b::d)) * part 5 (Nat.ofDigits 10 (b::d)) ≤ 10^K := by
  have H (p : ℕ) (hp : 2 ≤ p) (hdvd : p ∣ 10) :
      part p (Nat.ofDigits 10 (b::d)) ≤ p^K :=
    Nat.pow_le_pow_right (show 0<p by omega) ((valBound_digits hp hdvd hb d hd).trans hK)
  simpa only [← mul_pow, show (2:ℕ)*5=10 by decide] using
    Nat.mul_le_mul (H 2 (by decide) (by decide)) (H 5 (by decide) (by decide))

lemma sparse_parts {b : ℕ} {d : List ℕ} (hb : 0 < b) (hd : ∀ x ∈ b::d, x < 10)
    (hcount : ((b::d).filter (· != 0)).length ≤ 20) :
    part 2 (Nat.ofDigits 10 (b::d)) * part 5 (Nat.ofDigits 10 (b::d)) ≤ 10^1191137596756 := by
  have hlen : (d.filter (· != 0)).length ≤ 19 := by
    simp [hb.ne'] at hcount
    omega
  exact sparse_parts_bound (K := 1191137596756) hb hd
    ((valBound_mono hlen).trans (by decide : valBound 19 ≤ 1191137596756))

end A85

namespace A85

lemma small_linear (L : ℕ) (h : 10000 ≤ L) : 81*L ≤ 10^(L/1000) := by
  have step (q : ℕ) (hq : 10 ≤ q) : 81000*(q+1) ≤ 10^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      rw [pow_succ]
      omega
  have hh := step (L/1000) (by omega)
  omega

lemma sparse_rotation_large {d : List ℕ} {i : ℕ} (hi : i < d.length) (hne : d[i] ≠ 0) :
    10^(d.length-1) ≤ Nat.ofDigits 10 (d.rotate (i+1)) := by
  let w := d.rotate (i+1)
  have hwlen : w.length = d.length := List.length_rotate _ _
  have hw : w ≠ [] := by
    intro e
    rw [e] at hwlen
    simp only [List.length_nil] at hwlen
    omega
  have hlast : w.getLast hw ≠ 0 := by
    rw [List.getLast_eq_getElem]
    dsimp only [w]
    rw [List.getElem_rotate]
    have e : d.length-1+(i+1) = i+d.length := by omega
    simpa [List.length_rotate, e, Nat.mod_eq_of_lt hi] using hne
  have bound := Nat.pow_length_le_mul_ofDigits (b := 8) hw hlast
  change 10^w.length ≤ 10*Nat.ofDigits 10 w at bound
  rw [hwlen, show d.length = (d.length-1)+1 by omega, pow_succ] at bound
  change _ ≤ Nat.ofDigits 10 w
  omega

lemma sparse_cut {d : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < d.length) (hjn : d[j] ≠ 0)
    (hd : ∀ b ∈ d, b < 10) :
    ∃ c : ℕ, 0 < c ∧ c < 10^(j-i) ∧
      (Nat.ofDigits 10 (d.rotate (j+1))).gcd (Nat.ofDigits 10 (d.rotate (i+1))) ∣
        c*(10^d.length-1) := by
  let a := (d.drop (i+1)).take (j-i)
  let b := d.drop (j+1) ++ d.take (i+1)
  have ha : a.length = j-i := by
    simp [a, List.length_take, List.length_drop]
    omega
  have hna : a ≠ [] := by
    intro e
    rw [e] at ha
    simp only [List.length_nil] at ha
    omega
  have hlast : a.getLast hna ≠ 0 := by
    rw [List.getLast_eq_getElem]
    simp only [a, List.getElem_take, List.getElem_drop]
    change (List.take (j-i) (d.drop (i+1))).length = j-i at ha
    convert! hjn using 2
    omega
  have pos := Nat.pow_length_le_mul_ofDigits (b := 8) hna hlast
  change 10^a.length ≤ 10*Nat.ofDigits 10 a at pos
  have ha' : 0 < Nat.ofDigits 10 a := by
    have := Nat.pow_pos (n:=a.length) (by decide : 0<10)
    omega
  have e : i+1+(j-i)=j+1 := by omega
  have r1 : d.rotate (i+1) = a++b := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    dsimp only [a,b]
    rw [← List.append_assoc]
    have hh := List.take_append_drop (j-i) (d.drop (i+1))
    rw [List.drop_drop, e] at hh
    rw [hh]
  have r2 : d.rotate (j+1) = b++a := by
    rw [List.rotate_eq_drop_append_take (by omega), List.append_assoc]
    dsimp only [a,b]
    congr 1
    conv_lhs => rw [← e, List.take_add]
  have hab : b.length+a.length = d.length := by
    have hh := congrArg List.length r2
    simpa [List.length_rotate, List.length_append] using hh.symm
  refine ⟨Nat.ofDigits 10 a, ha', ?_, ?_⟩
  · rw [← ha]
    exact Nat.ofDigits_lt_base_pow_length (by decide) fun x hx =>
      hd x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · rw [r2, r1, ← hab]
    exact RotationGcd.block_gcd b a

lemma sparse_dominant {n : ℕ} (hs : OMA.S_oeis_a085135.Is7Smooth n) :
    ∃ p ∈ ({2,3,5,7} : Finset ℕ), n ≤ (part p n)^4 := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image ({2,3,5,7} : Finset ℕ)
    (fun p => part p n) ⟨2, by decide⟩
  refine ⟨p,hp,?_⟩
  calc
    n = part 2 n * part 5 n * part 3 n * part 7 n := smooth_eq_parts hs
    _ ≤ part p n * part p n * part p n * part p n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hmax 2 (by decide)) (hmax 5 (by decide)))
        (hmax 3 (by decide))) (hmax 7 (by decide))
    _ = (part p n)^4 := by ring

lemma sparse_incompatible {d : List ℕ} {i j p : ℕ}
    (hd : ∀ b ∈ d, b < 10)
    (hs : ∀ k : ℕ, OMA.S_oeis_a085135.Is7Smooth (Nat.ofDigits 10 (d.rotate k)))
    (hl : 10000 ≤ d.length) (hij : i < j) (hj : j < d.length)
    (hi : i < d.length) (hin : d[i] ≠ 0) (hjn : d[j] ≠ 0)
    (hp : p ∈ ({2,3,5,7} : Finset ℕ))
    (hpi : Nat.ofDigits 10 (d.rotate (i+1)) ≤ (part p (Nat.ofDigits 10 (d.rotate (i+1))))^4)
    (hpj : Nat.ofDigits 10 (d.rotate (j+1)) ≤ (part p (Nat.ofDigits 10 (d.rotate (j+1))))^4)
    (hclose : j-i ≤ d.length/5+1) : False := by
  let u := Nat.ofDigits 10 (d.rotate (j+1))
  let v := Nat.ofDigits 10 (d.rotate (i+1))
  obtain ⟨c,hc,hcs,hgcd⟩ := sparse_cut hij hj hjn hd
  have hcmm : min (part p u) (part p v) ≤ c*(9*d.length) :=
    common_part hp (hs (j+1)).1 (hs (i+1)).1 hc (by omega) hgcd
  have hmain : 10^(d.length-1) ≤ (min (part p u) (part p v))^4 := by
    rcases le_total (part p u) (part p v) with hu | hv
    · rw [min_eq_left hu]
      exact (sparse_rotation_large hj hjn).trans hpj
    · rw [min_eq_right hv]
      exact (sparse_rotation_large hi hin).trans hpi
  have hscale := small_linear d.length hl
  have bound : 10^(d.length-1) ≤ 10^((j-i+d.length/1000)*4) := calc
    _ ≤ (min (part p u) (part p v))^4 := hmain
    _ ≤ (c*(9*d.length))^4 := Nat.pow_le_pow_left hcmm _
    _ ≤ (10^(j-i)*10^(d.length/1000))^4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hcs.le (by omega)) _
    _ = _ := by rw [← pow_add, ← pow_mul]
  have he := (Nat.pow_le_pow_iff_right (a:=10) (by decide)).mp bound
  omega

/-- Within each of five position intervals the large prime parts must have distinct primes. -/
lemma sparse_bound (d : List ℕ) (hd : ∀ b ∈ d, b < 10)
    (hs : ∀ k : ℕ, OMA.S_oeis_a085135.Is7Smooth (Nat.ofDigits 10 (d.rotate k)))
    (hl : 10000 ≤ d.length) : (d.filter (· != 0)).length ≤ 20 := by
  classical
  let good := ((List.finRange d.length).filter fun i => d.get i != 0).toFinset
  have hcard : good.card = (d.filter (· != 0)).length := by
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    have hh := congrArg List.length (List.filter_map (p := (· != 0)) (f := d.get)
      (l := List.finRange d.length))
    simpa [List.map_get_finRange, Function.comp_def] using hh.symm
  let w := d.length/5+1
  have hw : 0<w := by dsimp [w]; omega
  choose P hP hval using fun i : Fin d.length => sparse_dominant (hs (i.val+1))
  let label (i : Fin d.length) := (i.val/w, P i)
  let tags := (Finset.range 5).product ({2,3,5,7} : Finset ℕ)
  have htag : tags.card = 20 := by decide
  have label_mem (i : Fin d.length) : label i ∈ tags := by
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hP i⟩
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    dsimp [w]
    omega
  have marked {i : Fin d.length} (hg : i ∈ good) : d[i.val] ≠ 0 := by
    simpa [good, List.mem_finRange] using hg
  have contradiction_of_pair {i j : Fin d.length} (hi : i ∈ good) (hj : j ∈ good)
      (hij : i < j) (he : label i = label j) : False := by
    have hwEq : i.val/w = j.val/w := congrArg Prod.fst he
    have hpEq : P i = P j := congrArg Prod.snd he
    have hclose : j.val-i.val ≤ w := by
      have hi' := Nat.div_add_mod i.val w
      have hj' := Nat.div_add_mod j.val w
      have := Nat.mod_lt j.val hw
      rw [hwEq] at hi'
      omega
    apply sparse_incompatible hd hs hl hij j.isLt i.isLt (marked hi) (marked hj)
      (hP i) (hval i) _ hclose
    rw [hpEq]
    exact hval j
  rw [← hcard, ← htag]
  refine Finset.card_le_card_of_injOn label (fun i _ => label_mem i) ?_
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (contradiction_of_pair hi hj hij he).elim
  · exact heq
  · exact (contradiction_of_pair hj hi hji he.symm).elim

end A85

namespace A85
open OMA.S_oeis_a085135

/-- At cut i, the most significant end of the full word has g i zeros.
Moving that block around gives the next cut, with its nonzero digit in the units place. -/
structure DigitCycle (L : ℕ) where
  m : ℕ
  X : ℕ → ℕ
  g : ℕ → ℕ
  hm : 2 ≤ m
  periodX : ∀ i, X (i+m) = X i
  periodG : ∀ i, g (i+m) = g i
  sumG : (∑ i ∈ Finset.range m, g i) + m = L
  lower : ∀ i, 10^(L-g i-1) ≤ X i
  upper : ∀ i, X i < 10^(L-g i)
  smooth : ∀ i, Is7Smooth (X i)
  digitWord : ∀ i, ∃ (b : ℕ) (tail : List ℕ), 0 < b ∧ (∀ x ∈ b::tail, x < 10) ∧
    ((b::tail).filter (· != 0)).length ≤ 20 ∧ Nat.ofDigits 10 (b::tail) = X i
  near : ∀ i, ∃ b, 0 < b ∧ b ≤ 9 ∧ b < X (i+1) ∧ X (i+1) ≡ b [MOD 10^(g i)] ∧
    (X i).gcd (X (i+1)) ∣ b * (10^L-1)
  far : ∀ i, ∃ c, 0 < c ∧ c < 10^(g (i+1)+2) ∧
    (X i).gcd (X (i+2)) ∣ c * (10^L-1)

end A85

namespace A85
open OMA.S_oeis_a085135

abbrev DigitBlock := ℕ × ℕ

def digitPiece (q : DigitBlock) : List ℕ := q.1 :: List.replicate q.2 0

/-- The blocks are ordered from the most significant end, while the expanded digits
use the little-endian convention of Nat.ofDigits. -/
def digitExpand : List DigitBlock → List ℕ
  | [] => []
  | q :: s => digitExpand s ++ digitPiece q

def validBlocks (s : List DigitBlock) := ∀ q ∈ s, 0 < q.1 ∧ q.1 < 10

lemma expand_append (s t : List DigitBlock) :
    digitExpand (s ++ t) = digitExpand t ++ digitExpand s := by
  induction s with
  | nil => simp [digitExpand]
  | cons q s ih => simp [digitExpand, ih, List.append_assoc]

lemma piece_value (q : DigitBlock) : Nat.ofDigits 10 (digitPiece q) = q.1 := by
  simp [digitPiece, Nat.ofDigits_cons]

lemma piece_len (q : DigitBlock) : (digitPiece q).length = q.2 + 1 := by simp [digitPiece]

lemma valid_tail {q s} (hs : validBlocks (q::s)) : validBlocks s :=
  fun a ha => hs a (List.mem_cons_of_mem _ ha)

lemma valid_digits {s} (hs : validBlocks s) : ∀ x ∈ digitExpand s, x < 10 := by
  induction s with
  | nil => simp [digitExpand]
  | cons q s ih =>
    intro x hx
    rcases List.mem_append.mp hx with hh | hh
    · exact ih (valid_tail hs) _ hh
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact (hs q (by simp)).2
      · have := List.eq_of_mem_replicate hh
        omega

lemma expand_len (s : List DigitBlock) :
    (s.map Prod.snd).sum + s.length = (digitExpand s).length := by
  induction s with
  | nil => rfl
  | cons q s ih => simp [digitExpand, piece_len]; omega

lemma parse_blocks {d : List ℕ} (hd : ∀ x ∈ d, x < 10) :
    ∃ (r : ℕ) (s : List DigitBlock), d = List.replicate r 0 ++ digitExpand s ∧ validBlocks s := by
  induction d with
  | nil => exact ⟨0, [], rfl, by simp [validBlocks]⟩
  | cons b d ih =>
    obtain ⟨r,s,he,hs⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    by_cases hb : b = 0
    · subst b
      exact ⟨r+1, s, by rw [he]; rfl, hs⟩
    · refine ⟨0, s ++ [(b,r)], ?_, ?_⟩
      · simpa [expand_append, digitExpand, digitPiece] using congrArg (List.cons b) he
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact hs q h
        · simpa [List.mem_singleton.mp h] using And.intro (Nat.pos_of_ne_zero hb) (hd b (by simp))

lemma cyclic_blocks {n : ℕ} (hn : 0 < n) (ht : ¬ IsTrivialTerm n) :
    ∃ s : List DigitBlock, 2 ≤ s.length ∧ validBlocks s ∧
      List.IsRotated (Nat.digits 10 n) (digitExpand s) := by
  obtain ⟨r,s,he,hs⟩ := parse_blocks (fun x hx => Nat.digits_lt_base (by decide : 1<10) hx)
      (d := Nat.digits 10 n)
  cases s with
  | nil =>
    have h := Nat.ofDigits_digits 10 n
    rw [he] at h
    simp [digitExpand] at h
    omega
  | cons q s =>
    have hq := hs q (by simp)
    cases s with
    | nil =>
      exfalso
      apply ht
      refine ⟨q.1,r,hq.1,by omega,?_⟩
      rw [← Nat.ofDigits_digits 10 n, he, Nat.ofDigits_append]
      simp [digitExpand, piece_value, Nat.mul_comm]
    | cons z zs =>
      let t := z :: zs
      refine ⟨(q.1,q.2+r)::t, by simp [t], ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact hq
        · exact hs a (List.mem_cons_of_mem _ h)
      · rw [he]
        convert (List.isRotated_append (l := List.replicate r 0) (l' := digitExpand (q::t))) using 1
        simp [digitExpand, digitPiece, -List.replicate_append_replicate, List.replicate_add, List.append_assoc, t]

def cycleWord (s : List DigitBlock) (i : ℕ) := digitExpand (s.rotate i)

def cycleGap (s : List DigitBlock) (i : ℕ) := ((s.rotate i).headD (0,0)).2

lemma valid_rotate {s} (hs : validBlocks s) (i : ℕ) : validBlocks (s.rotate i) :=
  fun q hq => hs q (List.mem_rotate.mp hq)

lemma cycle_period (s : List DigitBlock) (i : ℕ) : s.rotate (i+s.length) = s.rotate i := by
  rw [Nat.add_comm, ← List.rotate_rotate, List.rotate_length]

lemma cycle_rotates (s : List DigitBlock) (i : ℕ) : List.IsRotated (digitExpand s) (cycleWord s i) := by
  let k := i % s.length
  have he : digitExpand s = digitExpand (s.drop k) ++ digitExpand (s.take k) := by
    rw [← expand_append, List.take_append_drop]
  rw [cycleWord, List.rotate_eq_drop_append_take_mod, expand_append, he]
  exact List.isRotated_append

lemma cycle_gap_sum (s : List DigitBlock) :
    (∑ i ∈ Finset.range s.length, cycleGap s i) + s.length = (digitExpand s).length := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  have h (i : Fin s.length) : cycleGap s i = s[i.val].2 := by
    simp [cycleGap, List.headD_eq_head?_getD, List.head?_rotate i.isLt]
  simp_rw [h]
  rw [List.ofFn_getElem_eq_map s Prod.snd]
  exact expand_len s

lemma cycle_view {s : List DigitBlock} (hm : 2 ≤ s.length) (i : ℕ) :
    ∃ a b t, s.rotate i = a::b::t ∧ s.rotate (i+1) = b::(t++[a]) ∧
      s.rotate (i+2) = t ++ [a,b] := by
  generalize he : s.rotate i = v
  have hl := List.length_rotate s i
  rw [he] at hl
  cases v with
  | nil => simp at hl; omega
  | cons a t => cases t with
    | nil => simp at hl; omega
    | cons b t =>
      refine ⟨a,b,t,rfl,?_,?_⟩
      · rw [← List.rotate_rotate, he]; simp
      · rw [← List.rotate_rotate, he]; simp [List.append_assoc]

lemma blocks_head {s : List DigitBlock} (hn : s ≠ []) (hs : validBlocks s) :
    ∃ b t, digitExpand s = b::t ∧ 0 < b := by
  induction s using List.reverseRecOn with
  | nil => contradiction
  | append_singleton s q ih =>
    refine ⟨q.1, List.replicate q.2 0 ++ digitExpand s, ?_, (hs q (by simp)).1⟩
    simp [expand_append, digitExpand, digitPiece]

lemma size_of_block {q s} (hs : validBlocks (q::s)) :
    10^(digitExpand s).length ≤ Nat.ofDigits 10 (digitExpand (q::s)) ∧
      Nat.ofDigits 10 (digitExpand (q::s)) < 10^((digitExpand s).length+1) := by
  have hq := hs q (by simp)
  have lo := Nat.le_mul_of_pos_right (10^(digitExpand s).length) hq.1
  constructor
  · rw [digitExpand, Nat.ofDigits_append, piece_value]; omega
  · have he : digitExpand (q::s) = (digitExpand s ++ [q.1]) ++ List.replicate q.2 0 := by
      simp [digitExpand, digitPiece, List.append_assoc]
    rw [he, Nat.ofDigits_append_replicate_zero]
    have hd : ∀ x ∈ digitExpand s ++ [q.1], x < 10 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact valid_digits (valid_tail hs) _ h
      · simpa [List.mem_singleton.mp h] using hq.2
    simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hd

lemma cycle_bounds {s} (hm : 2 ≤ List.length s) (hs : validBlocks s) (i : ℕ) :
    10^((digitExpand s).length-cycleGap s i-1) ≤ Nat.ofDigits 10 (cycleWord s i) ∧
      Nat.ofDigits 10 (cycleWord s i) < 10^((digitExpand s).length-cycleGap s i) := by
  obtain ⟨a,b,t,h,_,_⟩ := cycle_view hm i
  have hv := valid_rotate hs i
  rw [h] at hv
  obtain ⟨hl,hu⟩ := size_of_block hv
  have hlen := (cycle_rotates s i).perm.length_eq
  rw [cycleWord,h,digitExpand,List.length_append,piece_len] at hlen
  have h₁ : (digitExpand s).length - a.2 - 1 = (digitExpand (b::t)).length := by omega
  have h₂ : (digitExpand s).length - a.2 = (digitExpand (b::t)).length + 1 := by omega
  simpa only [cycleWord, cycleGap, h, List.headD_cons, h₁, h₂, Nat.add_sub_cancel] using And.intro hl hu

lemma cycle_links {s} (hm : 2 ≤ List.length s) (hs : validBlocks s) (i : ℕ) :
    let X := fun j => Nat.ofDigits 10 (cycleWord s j)
    let M := 10^(digitExpand s).length - 1
    (∃ b, 0 < b ∧ b ≤ 9 ∧ b < X (i+1) ∧ X (i+1) ≡ b [MOD 10^(cycleGap s i)] ∧
      (X i).gcd (X (i+1)) ∣ b*M) ∧
    (∃ c, 0 < c ∧ c < 10^(cycleGap s (i+1)+2) ∧ (X i).gcd (X (i+2)) ∣ c*M) := by
  dsimp only
  obtain ⟨a,b,t,h₀,h₁,h₂⟩ := cycle_view hm i
  have hv := valid_rotate hs i
  rw [h₀] at hv
  have ha := hv a (by simp)
  have hb := hv b (by simp)
  let u := digitExpand t
  let pa := digitPiece a
  let pb := digitPiece b
  have va : Nat.ofDigits 10 pa = a.1 := piece_value a
  have vb : Nat.ofDigits 10 pb = b.1 := piece_value b
  have la : pa.length = a.2+1 := piece_len a
  have lb : pb.length = b.2+1 := piece_len b
  have e₀ : cycleWord s i = (u ++ pb) ++ pa := by rw [cycleWord,h₀]; rfl
  have e₁ : cycleWord s (i+1) = pa ++ (u ++ pb) := by
    simp [cycleWord, h₁, digitExpand, expand_append, List.append_assoc, pa,pb,u]
  have e₂ : cycleWord s (i+2) = (pb ++ pa) ++ u := by
    simp [cycleWord, h₂, digitExpand, expand_append, pa,pb,u]
  have hL := (cycle_rotates s i).perm.length_eq
  rw [e₀,List.length_append] at hL
  have hL' : (digitExpand s).length = u.length + (pb ++ pa).length := by
    simpa [List.length_append, Nat.add_assoc] using hL
  have hpos : 0 < Nat.ofDigits 10 (u++pb) := by
    rw [Nat.ofDigits_append,vb]
    have h := hb.1
    positivity
  have bg : cycleGap s i = a.2 := by simp [cycleGap,h₀]
  have bg' : cycleGap s (i+1) = b.2 := by simp [cycleGap,h₁]
  constructor
  · refine ⟨a.1,ha.1,by omega,?_,?_,?_⟩
    · rw [e₁,Nat.ofDigits_append,va]
      exact Nat.lt_add_of_pos_right (by positivity)
    · rw [e₁,Nat.ofDigits_append,va,la,bg]
      apply Nat.ModEq.of_dvd (pow_dvd_pow 10 (Nat.le_succ a.2))
      apply Nat.add_mul_mod_self_left
    · rw [e₀,e₁,hL,← va]
      exact RotationGcd.block_gcd (u++pb) pa
  · refine ⟨Nat.ofDigits 10 (pb++pa),?_,?_,?_⟩
    · rw [Nat.ofDigits_append,vb,va]
      omega
    · rw [bg']
      have hab : validBlocks [a,b] := by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption
      have h := (size_of_block hab).2
      simpa [digitExpand, piece_len, Nat.add_assoc, pa, pb] using h
    · rw [e₀,e₂,List.append_assoc,hL']
      exact RotationGcd.block_gcd u (pb++pa)

lemma makeCycle {n : ℕ} (hn : 0 < n) (hs : AllCyclicPermutations7Smooth n)
    (ht : ¬ IsTrivialTerm n) (hc : ((Nat.digits 10 n).filter (· != 0)).length ≤ 20) :
    Nonempty (DigitCycle (Nat.digits 10 n).length) := by
  obtain ⟨s, hm, hv, hr⟩ := cyclic_blocks hn ht
  have hrall (i : ℕ) := hr.trans (cycle_rotates s i)
  have len := hr.perm.length_eq
  refine ⟨{
    m := s.length, X := fun i => Nat.ofDigits 10 (cycleWord s i), g := cycleGap s
    hm := hm
    periodX := fun i => by simp only [cycleWord, cycle_period]
    periodG := fun i => by simp only [cycleGap, cycle_period]
    sumG := (cycle_gap_sum s).trans len.symm
    lower := fun i => by rw [len]; exact (cycle_bounds hm hv i).1
    upper := fun i => by rw [len]; exact (cycle_bounds hm hv i).2
    smooth := fun i => by obtain ⟨k,hk⟩ := hrall i; rw [← hk]; exact hs k
    digitWord := ?_
    near := fun i => by rw [len]; exact (cycle_links hm hv i).1
    far := fun i => by rw [len]; exact (cycle_links hm hv i).2
  }⟩
  intro i
  have hn' : s.rotate i ≠ [] := by
    intro he
    have h := List.length_rotate s i
    rw [he] at h
    simp at h
    omega
  obtain ⟨b,t,he,hb⟩ := blocks_head hn' (valid_rotate hv i)
  change cycleWord s i = b :: t at he
  refine ⟨b,t,hb,?_,?_,by rw [he]⟩
  · rw [← he]
    exact valid_digits (valid_rotate hv i)
  · rw [← he, ← (List.Perm.filter (· != 0) (hrall i).perm).length_eq]
    exact hc

end A85

namespace A85

lemma sum_shift_one {m : ℕ} (f : ℕ → ℕ) (h : f m = f 0) :
    (∑ i ∈ Finset.range m, f (i+1)) = ∑ i ∈ Finset.range m, f i := by
  have H := Finset.sum_range_succ' f m
  rw [Finset.sum_range_succ, h] at H
  omega

lemma sum_shift_two {m : ℕ} (f : ℕ → ℕ) (h : ∀ i, f (i+m) = f i) :
    (∑ i ∈ Finset.range m, f (i+2)) = ∑ i ∈ Finset.range m, f i := by
  have a := sum_shift_one (m := m) (fun i => f (i+1)) (by simpa [Nat.add_comm] using h 1)
  exact a.trans (sum_shift_one f (by simpa using h 0))

lemma two_step_size {A B L K g h t : ℕ} {p : ℕ} (ha : 10^(L-g-1) ≤ A)
    (hb : 10^(L-h-1) ≤ B) (ha' : A ≤ (10^K * (81*L)) * part p A)
    (hb' : B ≤ (10^K * (81*L)) * part p B)
    (hd : 81*L ≤ 10^(L/1000)) (hc : min (part p A) (part p B) ≤ 10^(t+2)*(9*L)) :
    L ≤ g+t+h + (K+2*(L/1000)+3) := by
  let w := min (L-g-1) (L-h-1)
  have wa : 10^w ≤ A := (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans ha
  have wb : 10^w ≤ B := (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans hb
  have he : 10^w ≤ 10^(K+(L/1000)) * 10^(t+2+(L/1000)) := calc
    10^w ≤ min A B := le_min wa wb
    _ ≤ min ((10^K*(81*L))*part p A) ((10^K*(81*L))*part p B) := min_le_min ha' hb'
    _ = (10^K*(81*L))*min (part p A) (part p B) := Nat.mul_min_mul_left ..
    _ ≤ (10^K*(81*L))*(10^(t+2)*(9*L)) := Nat.mul_le_mul_left _ hc
    _ ≤ (10^K*10^(L/1000))*(10^(t+2)*10^(L/1000)) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ (le_trans (by omega) hd))
    _ = _ := by rw [pow_add 10 K, pow_add 10 (t+2)]
  rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 10)] at he
  dsimp [w] at he
  omega

/-- A long cycle would force alternating large prime parts at 3 and 7.
Two cuts apart the large prime is shared, so each triple of gaps has a large sum. -/
lemma cycle_bound {L K : ℕ} (v : DigitCycle L)
    (hs : ∀ i, part 2 (v.X i) * part 5 (v.X i) ≤ 10^K)
    (hd : 81*L ≤ 10^(L/1000)) (hbig : 200*(K+100) ≤ L) : False := by
  have hL : 0 < L := by omega
  have gap (i : ℕ) : 4*v.g i ≤ 3*(L-v.g (i+1))+21 := by
    obtain ⟨b, hb, hb', hbx, hx, _⟩ := v.near i
    exact ScoutA085135.gap_lengths hb hb' hbx (v.smooth (i+1)).2 hx (v.upper _)
  have hm2 : v.m ≠ 2 := by
    intro he
    have h0 := gap 0
    have h1 := gap 1
    have hh := v.sumG
    have h2 := v.periodG 0
    simp [he, Finset.sum_range_succ] at hh
    simp [he] at h2
    norm_num at h0 h1
    omega
  let Q := 81*L
  have dominant (i : ℕ) : Q < part 3 (v.X i) ∨ Q < part 7 (v.X i) := by
    by_contra! hn
    have h0 := gap i
    have hh : K+L/1000+L/1000 < L-v.g i-1 := by omega
    have lo := (Nat.pow_lt_pow_right (by decide : 1 < 10) hh).trans_le (v.lower i)
    have hi : v.X i ≤ 10^(K+L/1000+L/1000) := calc
      v.X i = _ := smooth_eq_parts (v.smooth i)
      _ ≤ (10^K * 10^(L/1000)) * 10^(L/1000) := Nat.mul_le_mul
        (Nat.mul_le_mul (hs i) (hn.1.trans hd)) (hn.2.trans hd)
      _ = _ := by rw [pow_add 10 (K+L/1000), pow_add 10 K]
    omega
  have adj (i p : ℕ) (hp : p ∈ ({2,3,5,7} : Finset ℕ)) :
      min (part p (v.X i)) (part p (v.X (i+1))) ≤ Q := by
    obtain ⟨b, hb, hb', _, _, hg⟩ := v.near i
    apply (common_part hp (v.smooth i).1 (v.smooth (i+1)).1 hb hL hg).trans
    exact (Nat.mul_le_mul_right _ hb').trans_eq (by dsimp [Q]; ring)
  have adjacent (i : ℕ) :
      (part 3 (v.X i) ≤ Q ∧ part 7 (v.X (i+1)) ≤ Q) ∨
      (part 7 (v.X i) ≤ Q ∧ part 3 (v.X (i+1)) ≤ Q) := by
    have ha := dominant i
    have hb := dominant (i+1)
    have hc := adj i 3 (by decide)
    have he := adj i 7 (by decide)
    omega
  have opposite (i : ℕ) :
      (part 3 (v.X i) ≤ Q ∧ part 3 (v.X (i+2)) ≤ Q) ∨
      (part 7 (v.X i) ≤ Q ∧ part 7 (v.X (i+2)) ≤ Q) := by
    have ha := adjacent i
    have hb := adjacent (i+1)
    change (_ ∧ part 7 (v.X (i+2)) ≤ Q) ∨ (_ ∧ part 3 (v.X (i+2)) ≤ Q) at hb
    have hc := dominant (i+1)
    omega
  have hm4 : 4 ≤ v.m := by
    have h0 := v.hm
    by_contra! hn
    have hm3 : v.m = 3 := by omega
    have ha := opposite 0
    have hb := dominant 0
    have hc := dominant 2
    have he := adj 2 3 (by decide)
    have hf := adj 2 7 (by decide)
    have hp : v.X 3 = v.X 0 := by simpa [hm3] using v.periodX 0
    norm_num at ha he hf
    rw [hp] at he hf
    omega
  have hs3 (i : ℕ) (h : part 3 (v.X i) ≤ Q) :
      v.X i ≤ (10^K*Q)*part 7 (v.X i) := by
    calc
      v.X i = _ := smooth_eq_parts (v.smooth i)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hs i) h)
  have hs7 (i : ℕ) (h : part 7 (v.X i) ≤ Q) :
      v.X i ≤ (10^K*Q)*part 3 (v.X i) := by
    calc
      v.X i = _ := smooth_eq_parts (v.smooth i)
      _ = (part 2 (v.X i) * part 5 (v.X i) * part 7 (v.X i)) * part 3 (v.X i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hs i) h)
  let E := K+2*(L/1000)+3
  have step (i : ℕ) : L ≤ v.g i + v.g (i+1) + v.g (i+2) + E := by
    obtain ⟨c, hc, hc', hg⟩ := v.far i
    have aux (p : ℕ) (hp : p ∈ ({2,3,5,7} : Finset ℕ))
        (ha : v.X i ≤ (10^K*Q)*part p (v.X i)) (hb : v.X (i+2) ≤ (10^K*Q)*part p (v.X (i+2))) :
        L ≤ v.g i + v.g (i+1) + v.g (i+2) + E :=
      two_step_size (v.lower i) (v.lower (i+2)) ha hb hd
        ((common_part hp (v.smooth i).1 (v.smooth (i+2)).1 hc hL hg).trans
          (Nat.mul_le_mul_right _ hc'.le))
    rcases opposite i with ⟨a,b⟩ | ⟨a,b⟩
    · exact aux 7 (by decide) (hs3 i a) (hs3 (i+2) b)
    · exact aux 3 (by decide) (hs7 i a) (hs7 (i+2) b)
  have hsum := Finset.sum_le_sum (s := Finset.range v.m) (fun i _ => step i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [sum_shift_one v.g (by simpa using v.periodG 0), sum_shift_two v.g v.periodG] at hsum
  change v.m * L ≤ _ + v.m * E at hsum
  have hg := v.sumG
  have hE : 4*E < L := by dsimp [E]; omega
  have hm := Nat.mul_le_mul_right (L-E) hm4
  simp only [Nat.mul_sub] at hm
  omega

end A85

open OMA.S_oeis_a085135

lemma A85.digit_length_bound {n : ℕ} (hpos : 0 < n) (hrot : AllCyclicPermutations7Smooth n)
    (hnon : ¬ IsTrivialTerm n) : (Nat.digits 10 n).length < 238227519371200 := by
  let K : ℕ := 1191137596756
  let B : ℕ := 200 * (K+100)
  let d := Nat.digits 10 n
  have hbound : d.length < B := by
    by_contra! hbig
    have hl : 10000 ≤ d.length := (by decide : 10000 ≤ B).trans hbig
    have hd (x : ℕ) (hx : x ∈ d) : x < 10 := Nat.digits_lt_base (by decide) hx
    have hc := A85.sparse_bound d hd hrot hl
    obtain ⟨v⟩ := A85.makeCycle hpos hrot hnon hc
    have hparts (i : ℕ) : A85.part 2 (v.X i) * A85.part 5 (v.X i) ≤ 10^K := by
      obtain ⟨b, t, hb, ht, hct, hX⟩ := v.digitWord i
      rw [← hX]
      dsimp only [K]
      exact A85.sparse_parts hb ht hct
    exact A85.cycle_bound v hparts (A85.small_linear _ hl) hbig
  have he : B = 238227519371200 := by norm_num [B, K]
  exact hbound.trans_eq he

lemma A85.finite_of_digits_bounded {s : Set ℕ} {B : ℕ}
    (h : ∀ n ∈ s, (Nat.digits 10 n).length < B) : s.Finite := by
  apply (Set.finite_Iio (10^B : ℕ)).subset
  intro n hn
  exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide) (h n hn).le)

theorem OMA.solution : type_of% @OMA.S_oeis_a085135.main := by
  apply A85.finite_of_digits_bounded (B := 238227519371200)
  intro n hn
  exact A85.digit_length_bound hn.1 hn.2.1 hn.2.2
