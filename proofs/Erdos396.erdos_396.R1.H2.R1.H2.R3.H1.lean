import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3

/-! A growing cutoff for the eighteen-factor window.

For bounded primes we use the fixed-prime carry estimate shared by lts-carbon.
For larger primes the square cover leaves only failures with no carry. An
endpoint in a fixed residue class with no carry uses at most half the base-p
digits, rounded up, at each higher position. The resulting geometric saving
pays for summing over primes using the logarithm of the factorial.
For d ≥ 16 the large-prime part spends at most 1/(3d), and the two
other parts each spend at most 1/(12d).

The original proof is due to @mijuny and builds on @physbuzz's reduction. -/

open scoped Classical


private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

private lemma carry_of_max_digit {p t n : ℕ} (hp : p.Prime)
    (hdig : (n / p ^ t) % p = p - 1) :
    p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) ∧ t + 1 ≤ Nat.log p (2 * n) := by
  let q := p ^ t
  have hq : 0 < q := pow_pos hp.pos t
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2 : n / q = p * ((n / q) / p) + (n / q) % p := (Nat.div_add_mod (n / q) p).symm
  have hmod_q : n % q < q := Nat.mod_lt n hq
  have hmod_p : (n / q) % p < p := Nat.mod_lt (n / q) hp.pos
  have hlt : q * ((n / q) % p) + n % q < q * p := by
    have : q * ((n / q) % p) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
    have : q * (p - 1) + q = q * p := by
      calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdecomp : n = (q * ((n / q) % p) + n % q) + (q * p) * ((n / q) / p) := by
    conv_lhs => rw [h1, h2]
    ring
  have hrem : n % (q * p) = q * ((n / q) % p) + n % q := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hpow : p ^ (t + 1) = q * p := by rw [pow_succ]
  have hcarry : p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) := by
    rw [hpow, hrem]
    change q * p ≤ 2 * (q * ((n / p ^ t) % p) + n % q)
    rw [hdig]
    have hqp : q * p ≤ 2 * (q * (p - 1)) := by
      have : p ≤ 2 * (p - 1) := by omega
      calc q * p ≤ q * (2 * (p - 1)) := Nat.mul_le_mul_left q this
        _ = 2 * (q * (p - 1)) := by ring
    omega
  have h2n : p ^ (t + 1) ≤ 2 * n :=
    hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  exact ⟨hcarry, Nat.le_log_of_pow_le hp.one_lt h2n⟩

private noncomputable def maxDigitCount (p D n : ℕ) : ℕ :=
  ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card

private lemma maxDigitCount_le_centralBinom {p D n : ℕ} (hp : p.Prime) :
    maxDigitCount p D n ≤ n.centralBinom.factorization p := by
  have hinj : ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      dsimp only
      obtain ⟨_, hdig⟩ := Finset.mem_filter.mp ht
      obtain ⟨hcarry, hlog⟩ := carry_of_max_digit hp hdig
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
  exact hinj.trans (kummer_carry_le_centralBinom hp)

private lemma maxDigitCount_periodic {p D q u : ℕ} (hp : 0 < p) (_hu : u < p ^ D) :
    maxDigitCount p D (u + p ^ D * q) = maxDigitCount p D u := by
  unfold maxDigitCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ht => ?_
  have hsplit : p ^ D = p ^ t * (p * p ^ (D - t - 1)) := by
    rw [← pow_succ', ← pow_add, show t + (D - t - 1 + 1) = D by omega]
  have hdiv : (u + p ^ D * q) / p ^ t = u / p ^ t + p * (p ^ (D - t - 1) * q) := by
    have heq : u + p ^ D * q = u + p ^ t * (p * (p ^ (D - t - 1) * q)) := by
      rw [hsplit]
      ring
    rw [heq, Nat.add_mul_div_left _ _ (pow_pos hp t)]
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma maxDigitCount_split {p A s lo hi : ℕ} (hp : 0 < p) (hlo : lo < p ^ A) :
    maxDigitCount p (A + s) (lo + p ^ A * hi) =
      maxDigitCount p A lo + maxDigitCount p s hi := by
  rw [← maxDigitCount_periodic hp hlo (q := hi)]
  have count (D n : ℕ) : maxDigitCount p D n =
      ∑ t ∈ Finset.range D, (if (n/p^t)%p=p-1 then 1 else 0 : ℕ) := by
    simpa only [maxDigitCount, Nat.cast_id] using
      (Finset.sum_boole (R:=ℕ) (fun t => (n/p^t)%p=p-1) (Finset.range D)).symm
  simp only [count]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (pow_pos hp A), Nat.div_eq_of_lt hlo, zero_add]

private lemma card_zero_maxDigit {p s : ℕ} (hp : 2 ≤ p) :
    ((Finset.range (p ^ s)).filter (fun w => maxDigitCount p s w = 0)).card ≤ (p - 1) ^ s := by
  induction s with
  | zero => simp [maxDigitCount]
  | succ s ih =>
    let S := (Finset.range (p^s)).filter (fun v => maxDigitCount p s v=0)
    have h := calc
      ((Finset.range (p^(s+1))).filter (fun w => maxDigitCount p (s+1) w=0)).card
        ≤ (Finset.range (p-1) ×ˢ S).card := by
          refine Finset.card_le_card_of_injOn (fun w => (w%p,w/p)) ?_ ?_
          · intro w hw
            obtain ⟨hW,hZ⟩ := Finset.mem_filter.mp hw
            have decomp : w = w%p + p*(w/p) := by rw [add_comm,Nat.div_add_mod]
            have wm := Nat.mod_lt w (by omega : 0<p)
            have wb : w/p < p^s := by
              apply Nat.div_lt_of_lt_mul
              simpa only [pow_succ'] using Finset.mem_range.mp hW
            have hm : w%p < p^1 := by simpa only [pow_one] using wm
            have hs := maxDigitCount_split (A:=1) (s:=s) (hi:=w/p) (by omega) hm
            rw [pow_one,←decomp] at hs
            rw [show s+1=1+s by omega, hs] at hZ
            have small : w%p < p-1 := by
              by_contra! hn
              have eq : w%p=p-1 := by omega
              have one : maxDigitCount p 1 (w%p)=1 := by
                simp only [maxDigitCount,Finset.range_one,Finset.filter_singleton,
                  eq,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (show p-1<p by omega),
                  if_true,Finset.card_singleton]
              omega
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr small,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr wb, by
                change maxDigitCount p s (w/p)=0
                omega⟩⟩
          · intro x _ y _ eq
            obtain ⟨em,ed⟩ := Prod.mk.inj eq
            have hx := Nat.div_add_mod x p
            rw [em,ed,Nat.div_add_mod] at hx
            exact hx.symm
      _ = (p-1)*S.card := by rw [Finset.card_product,Finset.card_range]
      _ ≤ (p-1)*(p-1)^s := Nat.mul_le_mul_left _ ih
      _ = (p-1)^(s+1) := (pow_succ' ..).symm
    exact h

private lemma card_few_maxDigits {p : ℕ} (hp : 2 ≤ p) (B s : ℕ) :
    ((Finset.range (p ^ (B * s))).filter (fun u => maxDigitCount p (B * s) u < B)).card * p ^ s ≤
      B * p ^ (B * s) * (p - 1) ^ s := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit_len : (B + 1) * s = B * s + s := Nat.succ_mul B s
    let F1 := (Finset.range (p ^ ((B + 1) * s))).filter
      (fun u => maxDigitCount p ((B + 1) * s) u < B + 1)
    let FB := (Finset.range (p ^ (B * s))).filter
      (fun lo => maxDigitCount p (B * s) lo < B)
    let Zs := (Finset.range (p ^ s)).filter (fun hi => maxDigitCount p s hi = 0)
    let Left := Finset.range (p ^ (B * s)) ×ˢ Zs
    let Right := FB ×ˢ Finset.range (p ^ s)
    have hcard_le : F1.card ≤ (Left ∪ Right).card := by
      refine Finset.card_le_card_of_injOn (fun u => (u % p ^ (B * s), u / p ^ (B * s))) ?_ ?_
      · intro u hu
        obtain ⟨hu_r, hu_c⟩ := Finset.mem_filter.mp hu
        have hu_lt : u < p ^ (B * s) * p ^ s := by
          simpa [hsplit_len, pow_add] using Finset.mem_range.mp hu_r
        have hlo_lt : u % p ^ (B * s) < p ^ (B * s) := Nat.mod_lt u (pow_pos (by omega) _)
        have hhi_lt : u / p ^ (B * s) < p ^ s :=
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hu_lt)
        have heq : u % p ^ (B * s) + p ^ (B * s) * (u / p ^ (B * s)) = u := by
          rw [add_comm]
          exact Nat.div_add_mod u (p ^ (B * s))
        rw [hsplit_len, ← heq, maxDigitCount_split (by omega) hlo_lt] at hu_c
        by_cases hhi0 : maxDigitCount p s (u / p ^ (B * s)) = 0
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hlo_lt,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi_lt, hhi0⟩⟩)
        · have hlo_B : maxDigitCount p (B * s) (u % p ^ (B * s)) < B := by omega
          exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlo_lt, hlo_B⟩,
             Finset.mem_range.mpr hhi_lt⟩)
      · intro u1 _ u2 _ hpair
        have h1 := Prod.mk.inj hpair
        have e1 := (Nat.div_add_mod u1 (p ^ (B * s))).symm
        have e2 := (Nat.div_add_mod u2 (p ^ (B * s))).symm
        rw [h1.1, h1.2] at e1
        exact e1.trans e2.symm
    have hLeft_card : Left.card ≤ p ^ (B * s) * (p - 1) ^ s := by
      simpa only [Left, Finset.card_product, Finset.card_range] using
        Nat.mul_le_mul_left (p^(B*s)) (card_zero_maxDigit (s:=s) hp)
    have hRight_card : Right.card = FB.card * p ^ s := by
      simp [Right]
    have hF1_le : F1.card ≤ (B + 1) * p ^ (B * s) * (p - 1) ^ s := by
      calc F1.card
          ≤ (Left ∪ Right).card := hcard_le
        _ ≤ Left.card + Right.card := Finset.card_union_le _ _
        _ ≤ p ^ (B * s) * (p - 1) ^ s + FB.card * p ^ s := by
          rw [hRight_card]
          exact Nat.add_le_add_right hLeft_card _
        _ ≤ p ^ (B * s) * (p - 1) ^ s + B * p ^ (B * s) * (p - 1) ^ s :=
            Nat.add_le_add_left ih _
        _ = (B + 1) * p ^ (B * s) * (p - 1) ^ s := by ring
    calc F1.card * p ^ s
        ≤ ((B + 1) * p ^ (B * s) * (p - 1) ^ s) * p ^ s := Nat.mul_le_mul_right _ hF1_le
      _ = (B + 1) * (p ^ (B * s) * p ^ s) * (p - 1) ^ s := by ring
      _ = (B + 1) * p ^ ((B + 1) * s) * (p - 1) ^ s := by rw [← pow_add, ← hsplit_len]

private lemma split_window_18 (m : ℕ) :
    (m + 9).descFactorial 18 = m.descFactorial 9 * (m + 9).descFactorial 9 := by
  have gen : ∀ b : ℕ, (m + 9).descFactorial (9 + b) =
      m.descFactorial b * (m + 9).descFactorial 9 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.add_succ 9 b, Nat.descFactorial_succ (m + 9) (9 + b),
        Nat.descFactorial_succ m b, ih,
        show m + 9 - (9 + b) = m - b by omega, Nat.mul_assoc]
  exact gen 9

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma mod_hit_bound (N q c : ℕ) :
    ((Finset.range N).filter (fun n => n % q = c)).card ≤ N / q + 1 := by
  refine (Finset.card_le_card_of_injOn (fun n => n / q)
    (s := (Finset.range N).filter (fun n => n % q = c))
    (t := Finset.range (N / q + 1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    dsimp only
    have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  · intro a ha b hb hdiv
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have ea := (Nat.div_add_mod a q).symm
    have eb := (Nat.div_add_mod b q).symm
    dsimp only at hdiv
    rw [hdiv, hma, ← hmb] at ea
    exact ea.trans eb.symm

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma single_prime_scarce {p : ℕ} (hp : p.Prime) (K : ℕ) (hK : 0 < K) :
    ∃ L : ℕ, ∀ N ≥ L,
      K * ((Finset.range N).filter (fun m =>
        (m + 9).centralBinom.factorization p <
          (m.descFactorial 9).factorization p +
          ((m + 9).descFactorial 9).factorization p)).card ≤ N := by
  let r := 72 * K
  let B := 18 * r
  have hp2 : 2 ≤ p := hp.two_le
  have hpr_gt : 72 * K < p ^ r :=
    (lt_two_pow_self r).trans_le (Nat.pow_le_pow_left hp2 r)
  have hB_pos : 0 < B := by dsimp [B, r]; positivity
  have hratio_lt : ((p - 1 : ℕ) : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (show p - 1 < p by omega)
  have hratio_nn : 0 ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by positivity
  have htend : Filter.Tendsto (fun s : ℕ => (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ s)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have heps : (0 : ℝ) < 1 / (4 * (K : ℝ) * (B : ℝ)) := by positivity
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds heps))
  let s := max s₀ 1
  have hs_small : 4 * K * B * (p - 1) ^ s ≤ p ^ s := by
    have hs_lt := hs₀ s (le_max_left _ _)
    have hps_pos : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    rw [div_pow, div_lt_div_iff₀ hps_pos (by positivity)] at hs_lt
    have hR : ((4 * K * B * (p - 1) ^ s : ℕ) : ℝ) ≤ ((p ^ s : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hR
  let D := B * s
  let Q := p ^ D
  have hQ_pos : 0 < Q := pow_pos hp.pos D
  let FB := (Finset.range Q).filter (fun u => maxDigitCount p D u < B)
  have hFB_bound : 4 * K * FB.card ≤ Q := by
    have hc := card_few_maxDigits hp2 B s
    have hmul : 4 * K * (FB.card * p ^ s) ≤ Q * p ^ s := by
      calc 4 * K * (FB.card * p ^ s)
          ≤ 4 * K * (B * Q * (p - 1) ^ s) := Nat.mul_le_mul_left (4 * K) hc
        _ = Q * (4 * K * B * (p - 1) ^ s) := by ring
        _ ≤ Q * p ^ s := Nat.mul_le_mul_left Q hs_small
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) (pow_pos hp.pos s)
  refine ⟨144 * K + Q + 18, ?_⟩
  intro N hN
  let M := N + 9
  let Bad := (Finset.range N).filter (fun m =>
    (m + 9).centralBinom.factorization p <
      (m.descFactorial 9).factorization p + ((m + 9).descFactorial 9).factorization p)
  let Low := Finset.range 18
  let HighVal := (Finset.range 18).biUnion
    (fun i => (Finset.range M).filter (fun n => n % p ^ r = i % p ^ r))
  let FewCarries := (Finset.range M).filter (fun n => maxDigitCount p D n < B)
  have hBad_le : Bad.card ≤ Low.card + HighVal.card + FewCarries.card := by
    have hinj : Bad.card ≤ (Low ∪ HighVal ∪ FewCarries).card := by
      refine Finset.card_le_card_of_injOn (fun m => m + 9) ?_ ?_
      · intro m hm
        dsimp only
        obtain ⟨hm_r, hlt_val⟩ := Finset.mem_filter.mp hm
        have hmN : m < N := Finset.mem_range.mp hm_r
        have hnM : m + 9 ∈ Finset.range M := Finset.mem_range.mpr (by dsimp [M]; omega)
        by_cases hm9 : m < 9
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_range.mpr (by omega)))
        · have hm9' : 9 ≤ m := by omega
          have heq_fac : (m.descFactorial 9).factorization p +
              ((m + 9).descFactorial 9).factorization p =
              ((m + 9).descFactorial 18).factorization p := by
            rw [split_window_18 m,
              Nat.factorization_mul (descFactorial_ne_zero_of_le hm9')
                (descFactorial_ne_zero_of_le (by omega)),
              Finsupp.coe_add, Pi.add_apply]
          rw [heq_fac] at hlt_val
          by_cases hhigh : B ≤ ((m + 9).descFactorial 18).factorization p
          · rw [factorization_descFactorial_eq_sum (by omega) p] at hhigh
            have hex : ∃ i ∈ Finset.range 18, r ≤ (m + 9 - i).factorization p := by
              by_contra! hall
              have hsum_lt : ∑ i ∈ Finset.range 18, (m + 9 - i).factorization p <
                  ∑ _i ∈ Finset.range 18, r :=
                Finset.sum_lt_sum_of_nonempty (by simp) fun i hi => hall i hi
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
              dsimp [B] at hhigh
              omega
            obtain ⟨i, hi18, hir⟩ := hex
            have hi_lt : i < 18 := Finset.mem_range.mp hi18
            have hdvd : p ^ r ∣ m + 9 - i :=
              (hp.pow_dvd_iff_le_factorization (by omega)).mpr hir
            obtain ⟨c, hc⟩ := hdvd
            have hsum_eq : m + 9 = i + p ^ r * c := by omega
            have hmod : (m + 9) % p ^ r = i % p ^ r := by
              rw [hsum_eq, Nat.add_mul_mod_self_left]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, hi18, Finset.mem_filter.mpr ⟨hnM, hmod⟩⟩))
          · have hfew : maxDigitCount p D (m + 9) < B :=
              (maxDigitCount_le_centralBinom hp).trans_lt (by omega)
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnM, hfew⟩)
      · intro a _ b _ hab
        dsimp only at hab
        omega
    exact hinj.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hLow_card : 4 * K * Low.card = 72 * K := by
    rw [Finset.card_range]
    ring
  have hHigh_card : 4 * K * HighVal.card ≤ N + 9 + 72 * K := by
    have h1 : HighVal.card ≤ 18 * (M / p ^ r + 1) := by
      calc HighVal.card
          ≤ ∑ i ∈ Finset.range 18,
              ((Finset.range M).filter (fun n => n % p ^ r = i % p ^ r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range 18, (M / p ^ r + 1) :=
            Finset.sum_le_sum fun i _ => mod_hit_bound M (p ^ r) (i % p ^ r)
        _ = 18 * (M / p ^ r + 1) := by simp
    have h2 : M / p ^ r ≤ M / (72 * K) :=
      Nat.div_le_div_left hpr_gt.le (by positivity)
    have h3 : 72 * K * (M / (72 * K)) ≤ M := Nat.mul_div_le M (72 * K)
    calc 4 * K * HighVal.card
        ≤ 4 * K * (18 * (M / (72 * K) + 1)) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left 18 (Nat.add_le_add_right h2 1)))
      _ = 72 * K * (M / (72 * K)) + 72 * K := by ring
      _ ≤ M + 72 * K := Nat.add_le_add_right h3 _
      _ = N + 9 + 72 * K := rfl
  have hFew_card : FewCarries.card ≤ (M / Q + 1) * FB.card := by
    have hinj : FewCarries.card ≤ (Finset.range (M / Q + 1) ×ˢ FB).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n / Q, n % Q)) ?_ ?_
      · intro n hn
        dsimp only
        obtain ⟨hn_r, hn_c⟩ := Finset.mem_filter.mp hn
        have hnM : n < M := Finset.mem_range.mp hn_r
        have hmod_lt : n % Q < Q := Nat.mod_lt n hQ_pos
        have heq : n % Q + Q * (n / Q) = n := by
          rw [add_comm]
          exact Nat.div_add_mod n Q
        have hmod_c : maxDigitCount p D (n % Q) < B := by
          have hp_per := maxDigitCount_periodic hp.pos (D := D) (q := n / Q) hmod_lt
          change maxDigitCount p D (n % Q + Q * (n / Q)) = _ at hp_per
          rw [heq] at hp_per
          rwa [← hp_per]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnM.le)),
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_c⟩⟩
      · intro a _ b _ hpair
        have h1 := Prod.mk.inj hpair
        have ea := (Nat.div_add_mod a Q).symm
        have eb := (Nat.div_add_mod b Q).symm
        rw [h1.1, h1.2] at ea
        exact ea.trans eb.symm
    simpa using hinj
  have hFew_scaled : 4 * K * FewCarries.card ≤ N + 9 + Q := by
    have hmul1 : 4 * K * FewCarries.card ≤ (M / Q + 1) * (4 * K * FB.card) := by
      calc 4 * K * FewCarries.card
          ≤ 4 * K * ((M / Q + 1) * FB.card) := Nat.mul_le_mul_left _ hFew_card
        _ = (M / Q + 1) * (4 * K * FB.card) := by ring
    have hmul2 : (M / Q + 1) * (4 * K * FB.card) ≤ (M / Q + 1) * Q :=
      Nat.mul_le_mul_left _ hFB_bound
    have hdivQ : (M / Q) * Q ≤ M := Nat.div_mul_le_self M Q
    calc 4 * K * FewCarries.card
        ≤ (M / Q + 1) * Q := hmul1.trans hmul2
      _ = (M / Q) * Q + Q := by ring
      _ ≤ M + Q := Nat.add_le_add_right hdivQ Q
      _ = N + 9 + Q := rfl
  have hmul_sum : 4 * (K * Bad.card) ≤
      4 * K * Low.card + 4 * K * HighVal.card + 4 * K * FewCarries.card := by
    calc 4 * (K * Bad.card)
        = (4 * K) * Bad.card := by ring
      _ ≤ (4 * K) * (Low.card + HighVal.card + FewCarries.card) :=
          Nat.mul_le_mul_left (4 * K) hBad_le
      _ = 4 * K * Low.card + 4 * K * HighVal.card + 4 * K * FewCarries.card := by ring
  have htotal4 : 4 * (K * Bad.card) ≤ 4 * N := by
    linarith [hmul_sum, hLow_card, hHigh_card, hFew_scaled, hN]
  exact Nat.le_of_mul_le_mul_left htotal4 (by decide : 0 < 4)


open Finset OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
open scoped Classical

private def smallDigitBox (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => ((range (p/2+1)) ×ˢ smallDigitBox p s).image (fun z => z.1 + p*z.2)

private lemma box_size (p s : ℕ) : (smallDigitBox p s).card ≤ (p/2+1)^s := by
  induction s with
  | zero => simp [smallDigitBox]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = (p/2+1) * (smallDigitBox p s).card := by rw [card_product,card_range]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private lemma no_carries {p n : ℕ} (hp : p.Prime) (h : ¬p ∣ n.centralBinom) (j : ℕ) :
    2*(n % p^(j+1)) < p^(j+1) := by
  by_contra! hc
  have hpow := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hmem : j+1 ∈ (Icc 1 (Nat.log p (2*n))).filter (fun u => p^u ≤ 2*(n%p^u)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le hp.one_lt hpow⟩,hc⟩
  exact h (Nat.dvd_of_factorization_pos (lt_of_lt_of_le (card_pos.mpr ⟨_,hmem⟩)
    (kummer_carry_le_centralBinom hp)).ne')

private lemma drop_digit {p n : ℕ} (_hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) :
    ∀ j : ℕ, 2*((n/p)%p^(j+1)) < p^(j+1) := by
  intro j
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  have hh := h (j+1)
  rw [pow_succ' p (j+1),Nat.mod_mul] at hh
  nlinarith only [hh,Nat.zero_le (n%p)]

private lemma in_box {p n : ℕ} (hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) (s : ℕ) :
    n%p^s ∈ smallDigitBox p s := by
  induction s generalizing n with
  | zero => simp [smallDigitBox, Nat.mod_one]
  | succ s ih =>
    have h0 := h 0
    simp only [zero_add,pow_one] at h0
    rw [pow_succ',Nat.mod_mul]
    exact mem_image.mpr ⟨(n%p,n/p%p^s),mem_product.mpr
      ⟨mem_range.mpr (by omega),ih (drop_digit hp h)⟩,rfl⟩

private def hit (N p i : ℕ) := (range N).filter (fun n => n%p=i ∧ ¬ p ∣ n.centralBinom)

private lemma hit_size {p N : ℕ} (hp : p.Prime) (s i : ℕ) (hcut : p^(s+1) ≤ N) :
    (hit N p i).card ≤ (p/2+1)^s * (2*(N/p^(s+1))) := by
  let Q := p^(s+1)
  let residues := (smallDigitBox p s).image (fun u => i+p*u)
  let fiber := fun c => (range N).filter (fun n => n%Q=c)
  have cov : hit N p i ⊆ residues.biUnion fiber := by
    intro n hn
    obtain ⟨hnN,eq,nh⟩ := mem_filter.mp hn
    have hb := in_box hp.pos (drop_digit hp.pos (no_carries hp nh)) s
    apply mem_biUnion.mpr
    refine ⟨i+p*(n/p%p^s),mem_image_of_mem _ hb,mem_filter.mpr ⟨hnN,?_⟩⟩
    simp only [Q,pow_succ',Nat.mod_mul,eq]
  have hres : residues.card ≤ (p/2+1)^s := card_image_le.trans (box_size p s)
  have hq : 0 < N / Q := Nat.div_pos hcut (pow_pos hp.pos _)
  calc
    _ ≤ ∑ c ∈ residues, (fiber c).card := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _c ∈ residues, (2*(N/Q)) := sum_le_sum (fun c _ => (mod_hit_bound N Q c).trans (by omega))
    _ = residues.card * (2*(N/Q)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hres

private lemma savings (s : ℕ) (hs : 15 ≤ s) : 108*(s+1)*(s+2)*501^s ≤ 1000^s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have step : 501*(s+1+1)*(s+1+2) ≤ 1000*(s+1)*(s+2) := by
      have h : 501*(s+1+2) ≤ 1000*(s+1) := by omega
      calc
        _ = (501*(s+1+2))*(s+2) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h
    calc
      _ = (108*501^s)*(501*(s+1+1)*(s+1+2)) := by rw [pow_succ 501]; ring
      _ ≤ (108*501^s)*(1000*(s+1)*(s+2)) := Nat.mul_le_mul_left _ step
      _ = (108*(s+1)*(s+2)*501^s)*1000 := by ring
      _ ≤ _ := by rw [pow_succ 1000]; exact Nat.mul_le_mul_right _ ih

/-- Each residue class spends at most its share of the factorial log budget. -/
private lemma hit_scaled {p N d : ℕ} (hp : p.Prime) (hp1000 : 1000 ≤ p) (hd : 16 ≤ d)
    (hcut : p^d ≤ N) (i : ℕ) :
    (54*d : ℝ) * (hit N p i).card * Real.log N ≤ (N/p : ℕ) * Real.log p := by
  let s := Nat.log p N - 1
  have hdlog := Nat.le_log_of_pow_le hp.one_lt hcut
  have hs : 15 ≤ s := by dsimp [s]; omega
  have hslog : Nat.log p N = s+1 := by dsimp [s]; omega
  have hNpos : 0 < N := (pow_pos hp.pos d).trans_le hcut
  have hpow : p^(s+1) ≤ N := hslog ▸ Nat.pow_log_le_self p hNpos.ne'
  have hstep : 108*d*(s+2)*(p/2+1)^s ≤ p^s := by
    apply Nat.le_of_mul_le_mul_right (c := 1000^s) _ (by positivity)
    have hf : (p/2+1)*1000 ≤ 501*p := by omega
    calc
      _ = (108*d*(s+2))*((p/2+1)*1000)^s := by rw [mul_pow]; ring
      _ ≤ (108*(s+1)*(s+2))*(501*p)^s := Nat.mul_le_mul (by
        have hd' : d ≤ s+1 := by omega
        nlinarith only [Nat.mul_le_mul_right (108*(s+2)) hd']) (Nat.pow_le_pow_left hf _)
      _ = (108*(s+1)*(s+2)*501^s)*p^s := by rw [mul_pow]; ring
      _ ≤ 1000^s*p^s := Nat.mul_le_mul_right _ (savings s hs)
      _ = _ := mul_comm .. 
  have hcard : 54*d*(s+2)*(hit N p i).card ≤ N/p := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left (54*d*(s+2)) (hit_size hp s i hpow)
      _ = (108*d*(s+2)*(p/2+1)^s)*(N/p^(s+1)) := by ring
      _ ≤ p^s*(N/p^(s+1)) := Nat.mul_le_mul_right _ hstep
      _ ≤ _ := by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (N/p) (p^s)
  have hupper : N < p^(s+2) := by
    simpa [hslog] using (Nat.lt_pow_succ_log_self hp.one_lt N)
  have hlog : Real.log N ≤ ((s:ℝ)+2)*Real.log p := by
    have := Real.log_le_log (by exact_mod_cast hNpos) (show (N:ℝ) ≤ (p:ℝ)^(s+2) by exact_mod_cast hupper.le)
    simpa [Real.log_pow] using this
  have hc : (54:ℝ)*d*(s+2:ℕ)*(hit N p i).card ≤ (N/p:ℕ) := by exact_mod_cast hcard
  push_cast at hc
  calc
    _ ≤ ((54:ℝ)*d)*(hit N p i).card*(((s:ℝ)+2)*Real.log p) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (Nat.cast_nonneg _))
    _ = ((54:ℝ)*d*((s:ℝ)+2)*(hit N p i).card)*Real.log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp.one_le))

open Finset
open scoped Classical

private noncomputable def shortBad (N T : ℕ) := (range N).filter (fun n => 18 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ≤ T ∧
  n.centralBinom.factorization p < (n.descFactorial 18).factorization p)

private lemma finite_cutoff (T K : ℕ) (hK : 0 < K) :
    ∃ L, ∀ N ≥ L, K * (shortBad N T).card ≤ N := by
  let P := (range (T+1)).filter Nat.Prime
  let J := K*(T+1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let lim := fun p : ℕ => if hp : p.Prime then (single_prime_scarce hp J hJ).choose else 0
  refine ⟨P.sup lim,?_⟩
  intro N hN
  let V := fun p => (range N).filter (fun m : ℕ =>
    (m+9).centralBinom.factorization p <
      (m.descFactorial 9).factorization p + ((m+9).descFactorial 9).factorization p)
  have each (p) (hpP : p ∈ P) : J*(V p).card ≤ N := by
    have hp := (mem_filter.mp hpP).2
    have hl := (le_sup (f := lim) hpP).trans hN
    simp only [lim,dif_pos hp] at hl
    exact (single_prime_scarce hp J hJ).choose_spec N hl
  have inj : (shortBad N T).card ≤ (P.biUnion V).card := by
    apply card_le_card_of_injOn (fun n => n-9)
    · intro n hn
      obtain ⟨hnN,h18,p,hp,hT,hbad⟩ := mem_filter.mp hn
      have hn9 : n-9+9 = n := by omega
      have hmul := split_window_18 (n-9)
      rw [hn9] at hmul
      rw [hmul,Nat.factorization_mul (descFactorial_ne_zero_of_le (by omega))
        (descFactorial_ne_zero_of_le (by omega)),Finsupp.coe_add,Pi.add_apply] at hbad
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
        mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hnN)),by simpa [hn9] using hbad⟩⟩
    · intro a ha b hb h
      have := (mem_filter.mp ha).2.1
      have := (mem_filter.mp hb).2.1
      dsimp only at h
      omega
  have total : (K*(shortBad N T).card)*(T+1) ≤ N*(T+1) := calc
    _ = J*(shortBad N T).card := by dsimp [J]; ring
    _ ≤ J * ∑ p ∈ P, (V p).card := Nat.mul_le_mul_left _ (inj.trans card_biUnion_le)
    _ = ∑ p ∈ P, J*(V p).card := mul_sum ..
    _ ≤ ∑ _p ∈ P, N := sum_le_sum each
    _ = N*P.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left N ((card_filter_le ..).trans_eq (card_range ..))
  exact Nat.le_of_mul_le_mul_right total (by omega)

/-- Legendre’s formula bounds the first-power contributions by the log of the factorial. -/
private lemma prime_budget (N : ℕ) (_hN : 0 < N) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ)*Real.log p ≤ (N:ℝ)*Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ)*Real.log p ≤ (f.factorization p : ℝ)*Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl,Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

open Finset OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H1 := by
  refine ⟨16,?_⟩
  intro d hd
  let T := 216*d
  have hT : 18 < T := by dsimp [T]; omega
  obtain ⟨L, hsmall⟩ := finite_cutoff T (12*d) (by omega)
  refine ⟨max L 2,?_⟩
  intro N hN
  have hN₂ : 2 ≤ N := by omega
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨E,he,hE⟩ := square_cover N T 18 (by omega)
  have eBudget : (12*d)*E.card ≤ N := calc
    _ ≤ (12*d)*(18*(N/T)) := Nat.mul_le_mul_left _ he
    _ = N/T*T := by dsimp [T];ring
    _ ≤ _ := Nat.div_mul_le_self ..
  let P := N.factorial.primeFactors.filter (fun p => T < p ∧ p^d ≤ N)
  let U := fun i => P.biUnion (fun p => hit N p i)
  let B := (range 18).biUnion U
  have per (i : ℕ) : (54*d)*(U i).card ≤ N := by
    have hcard : ((U i).card : ℝ) ≤ ∑ p ∈ P, ((hit N p i).card : ℝ) := by exact_mod_cast card_biUnion_le
    have each (p) (hpP : p ∈ P) := hit_scaled (Nat.prime_of_mem_primeFactors (mem_filter.mp hpP).1)
      (show 1000 ≤ p by have := (mem_filter.mp hpP).2.1; omega) hd (mem_filter.mp hpP).2.2 i
    have hmul : ((54:ℝ)*d*(U i).card)*Real.log N ≤ N*Real.log N := calc
      _ ≤ ((54:ℝ)*d*(∑ p ∈ P, ((hit N p i).card:ℝ)))*Real.log N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) logpos.le
      _ = ∑ p ∈ P, ((54:ℝ)*d*(hit N p i).card*Real.log N) := by rw [mul_sum,sum_mul]
      _ ≤ _ := sum_le_sum each
      _ ≤ _ := prime_budget N (by omega) P (filter_subset ..)
    exact_mod_cast (le_of_mul_le_mul_right hmul logpos)
  have bBudget : (3*d)*B.card ≤ N := by
    have hh : ((3*d)*B.card)*18 ≤ N*18 := calc
      _ = (54*d)*B.card := by ring
      _ ≤ (54*d)*(∑ i ∈ range 18, (U i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range 18, (54*d)*(U i).card := mul_sum ..
      _ ≤ ∑ _i ∈ range 18, N := sum_le_sum (fun i _ => per i)
      _ = _ := by simp [mul_comm]
    exact Nat.le_of_mul_le_mul_right hh (by decide)
  let bad := (range N).filter (fun n => 18 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
    n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  change (2*d)*bad.card ≤ N
  have cov : bad ⊆ shortBad N T ∪ E ∪ B := by
    intro n hn
    obtain ⟨hnN,h18,p,hp,hcut,hlt⟩ := mem_filter.mp hn
    by_cases hsmallp : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnN,h18,p,hp,hsmallp,hlt⟩))
    have hnz := (Nat.descFactorial_pos.mpr h18).ne'
    by_cases hsq : 2 ≤ (n.descFactorial 18).factorization p
    · obtain ⟨i,hi,hv⟩ := square_offset hp 18 h18 (by omega) ((hp.pow_dvd_iff_le_factorization hnz).mpr hsq)
      exact mem_union_left _ (mem_union_right _ (hE n (mem_range.mp hnN) h18 i hi p (by omega) hv))
    have hdv := Nat.dvd_of_factorization_pos (show (n.descFactorial 18).factorization p ≠ 0 by omega)
    obtain ⟨i,hi,hdiv⟩ := divisor_offset hp 18 hdv
    have hpp : p ≤ N := (Nat.le_of_dvd (show 0 < n-i by omega) hdiv).trans
      ((Nat.sub_le n i).trans (mem_range.mp hnN).le)
    have hpP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_factorial hp.pos hpp,Nat.factorial_ne_zero _⟩,by omega,hcut⟩
    have notD : ¬ p ∣ n.centralBinom := by
      intro dv
      have := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' dv
      omega
    obtain ⟨k,hk⟩ := hdiv
    have heq : n = i+p*k := by omega
    have hm : n%p = i := by rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,hpP,mem_filter.mpr ⟨hnN,hm,notD⟩⟩⟩)
  have bound : bad.card ≤ (shortBad N T).card + E.card + B.card :=
    (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have sm := hsmall N (by omega)
  have total := Nat.mul_le_mul_left (12*d) bound
  simp only [Nat.mul_add] at total
  nlinarith only [sm,eBudget,bBudget,total]
