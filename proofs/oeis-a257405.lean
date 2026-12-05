import OMAStatements.S_oeis_a257405
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a257405 Finset

noncomputable abbrev x (n : ℕ) := (terms n).getLastD 1
noncomputable abbrev S (n : ℕ) := (terms n).toFinset

lemma len (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma xs (n : ℕ) : x (n+1) = step (n+2) (terms n) := by simp [x, terms]
lemma Ssucc (n : ℕ) : S (n+1) = insert (x (n+1)) (S n) := by simp [S, terms]
lemma self_mem (n : ℕ) : x n ∈ S n := by cases n with
  | zero => decide
  | succ n => rw [Ssucc]; exact mem_insert_self ..
lemma Smono : Monotone S := monotone_nat_of_le_succ fun n => by
  rw [Ssucc]; exact subset_insert ..
lemma scard (n : ℕ) : (S n).card ≤ n+1 := len n ▸ List.toFinset_card_le _
lemma axis (n : ℕ) : a (n+1) = x n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [a,Nat.add_sub_cancel, terms, xs]
    rw [List.getD_append_right _ _ _ _ (by rw [len])]
    simp [len]

def ok (n k : ℕ) := 0 < k ∧ k ∉ S n ∧ 1 < Nat.gcd k (x n)

lemma select (n : ℕ) (hx : 1 < x n) (hc : ¬ (n+2).Prime) :
    IsLeast {k | ok n k} (x (n+1)) := by
  let t := (S n).sup id + 1
  have ht : (S n).sup id < t*x n := by
    have := Nat.le_mul_of_pos_right t (by omega : 0 < x n)
    dsimp [t] at *; omega
  have hw : ok n (t*x n) := ⟨by omega, fun h => (not_le_of_gt ht) (le_sup (f := id) h),
    by simpa using hx⟩
  rw [xs, step, if_neg hc]
  simp only [ok,S,List.mem_toFinset] at *
  exact ⟨Nat.sInf_mem ⟨_,hw⟩, fun _ hk => Nat.sInf_le hk⟩

lemma gt (n : ℕ) : 1 < x (n+1) := by
  induction n with
  | zero => rw [xs,step,if_pos (by decide)]; decide
  | succ n ih =>
    by_cases hp : (n+1+2).Prime
    · rw [xs,step,if_pos hp]; omega
    · have h := (select (n+1) ih hp).1
      exact lt_of_lt_of_le h.2.2 (Nat.le_of_dvd h.1 (Nat.gcd_dvd_left ..))

lemma sel (n : ℕ) (hc : ¬ (n+2).Prime) : IsLeast {k | ok n k} (x (n+1)) := select n (by
  cases n with
  | zero => exact (hc (by decide)).elim
  | succ i => exact gt i) hc

lemma driver (n : ℕ) (hc : ¬ (n+2).Prime) :
    ∃ q r, q.Prime ∧ q ∣ x n ∧ 0 < r ∧ x (n+1) = q*r ∧
      ∀ i, 0 < i → i ≤ r → q*i ∈ S (n+1) := by
  have hs := sel n hc
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by have := hs.1.2.2; omega :
    (x (n+1)).gcd (x n) ≠ 1)
  have hd1 := hd.trans (Nat.gcd_dvd_left ..)
  have hd2 := hd.trans (Nat.gcd_dvd_right ..)
  obtain ⟨r, hr⟩ := hd1
  refine ⟨q,r,hq,hd2,?_,hr,?_⟩
  · by_contra! he
    have h0 : x (n+1) = 0 := by simpa only [Nat.eq_zero_of_le_zero he,Nat.mul_zero] using hr
    exact (Nat.ne_of_gt hs.1.1) h0
  intro i hi hir
  by_cases he : i = r
  · simpa [he, ← hr] using self_mem (n+1)
  by_contra hn
  have ho : ok n (q*i) := by
    refine ⟨Nat.mul_pos hq.pos hi,fun h => hn (Smono (Nat.le_succ n) h),?_⟩
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hi))
      (Nat.dvd_gcd (dvd_mul_right ..) hd2))
  have hh := hs.2 ho
  rw [hr] at hh
  have := Nat.le_of_mul_le_mul_left hh hq.pos
  omega

lemma rank_le {n q r : ℕ} (hq : 0 < q) (hf : ∀ i, 0 < i → i ≤ r → q*i ∈ S n) :
    r ≤ n+1 := by
  have h := Finset.card_le_card_of_injOn (s := Icc 1 r) (t := S n) (q*·)
    (fun i hi => hf i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq he)
  simpa using h.trans (scard n)

lemma factors (n : ℕ) : ∀ v ∈ S n, ∀ q, q.Prime → q ∣ v → q ≤ n+1 := by
  induction n with
  | zero =>
    intro v hv q hq hd
    change v ∈ ([1] : List ℕ).toFinset at hv
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,mem_singleton] at hv
    rw [hv] at hd
    exact Nat.le_of_dvd (by decide) hd
  | succ n ih =>
    intro v hv q hq hd
    rw [Ssucc,mem_insert] at hv
    rcases hv with rfl | hold
    · by_cases hp : (n+2).Prime
      · rw [xs,step,if_pos hp] at hd
        exact Nat.le_of_dvd (by omega) hd
      obtain ⟨d,r,hpd,hdd,hr,he,hf⟩ := driver n hp
      rw [he] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · have := ih _ (self_mem n) _ hq (h.trans hdd)
        omega
      · exact (Nat.le_of_dvd hr h).trans (rank_le hpd.pos hf)
    · exact (ih _ hold _ hq hd).trans (by omega)

lemma fresh (n : ℕ) : x (n+1) ∉ S n := by
  by_cases hp : (n+2).Prime
  · rw [xs,step,if_pos hp]
    intro h
    have := factors n _ h _ hp (dvd_refl _)
    omega
  exact (sel n hp).1.2.1

lemma cardS (n : ℕ) : (S n).card = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ssucc,card_insert_of_notMem (fresh n),ih]

lemma memS (n v : ℕ) : v ∈ S n ↔ ∃ i ≤ n, x i = v := by
  induction n with
  | zero => simp [S,terms,x,eq_comm]
  | succ n ih =>
    rw [Ssucc,mem_insert,ih]
    constructor
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨_,le_rfl,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i = n+1
      · exact Or.inl (congrArg x h)
      · exact Or.inr ⟨i,by omega,rfl⟩

lemma xinj : Function.Injective x := by
  have h : ∀ i k, i < k → x i ≠ x k := by
    intro i k hi he
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact fresh n ((memS ..).2 ⟨_,by omega,he⟩)
  intro i k he
  rcases lt_trichotomy i k with hl | hq | hg
  · exact (h i k hl he).elim
  · exact hq
  · exact (h k i hg he.symm).elim

lemma xpos (n : ℕ) : 0 < x n := by cases n with
  | zero => decide
  | succ n => exact (gt n).trans' (by decide)

lemma size (n : ℕ) : x n ≤ (n+1)^2 := by
  cases n with
  | zero => decide
  | succ n =>
    by_cases hp : (n+2).Prime
    · rw [xs,step,if_pos hp]; nlinarith
    obtain ⟨q,r,hq,hd,_,he,hf⟩ := driver n hp
    have h1 := factors n _ (self_mem n) _ hq hd
    have h2 := rank_le hq.pos hf
    rw [he,pow_two]
    exact Nat.mul_le_mul (by omega) h2

noncomputable def bad (n p : ℕ) := (S n).filter (p ∣ ·)
noncomputable def part (n p q : ℕ) := (bad n p).filter (q ∣ ·)

lemma bad_bound {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (missing : ∀ i, x i ≠ m) (n : ℕ) :
    (bad n p).card ≤ (n+2).primeCounting + m := by
  let I := (range (n+1)).filter fun i => p ∣ x i
  have hcard : (bad n p).card ≤ I.card := by
    apply (card_le_card (t := I.image x) _).trans card_image_le
    intro v hv
    obtain ⟨hv,hdv⟩ := mem_filter.mp hv
    obtain ⟨i,hi,rfl⟩ := (memS ..).1 hv
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hdv⟩,rfl⟩
  let P := I.filter (fun i => (i+2).Prime)
  let C := I.filter (fun i => ¬ (i+2).Prime)
  have h1 : P.card ≤ (n+2).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn (fun i => i+2)
    · intro i hi
      obtain ⟨hi,hp'⟩ := mem_filter.mp hi
      have h := mem_range.mp (mem_filter.mp hi).1
      simpa [Nat.mem_primesLE, hp'] using (show i+2 ≤ n+2 by omega)
    · intro _ _ _ _ h; exact Nat.add_right_cancel h
  have h2 : C.card ≤ m := by
    have hh : C.card ≤ (Icc 1 m).card := by
      apply card_le_card_of_injOn (fun i => x (i+1))
      · intro i hi
        obtain ⟨hi,hc⟩ := mem_filter.mp hi
        have hs := sel i hc
        refine mem_Icc.mpr ⟨xpos _,hs.2 ⟨hm,?_,?_⟩⟩
        · intro hh
          obtain ⟨k,_,hk⟩ := (memS ..).1 hh
          exact missing k hk
        · exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
            (Nat.dvd_gcd hd (mem_filter.mp hi).2))
      · intro _ _ _ _ he
        have := xinj he
        omega
    simpa using hh
  have hsum : P.card + C.card = I.card := card_filter_add_card_filter_not ..
  omega

lemma cofactor_bound {n p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ i, 0 < i → i ≤ r → q*i ∈ S n) :
    r < p*((part n p q).card + 1) := by
  have h : (Icc 1 (r/p)).card ≤ (part n p q).card := by
    apply card_le_card_of_injOn (fun i => q*(p*i))
    · intro i hi
      obtain ⟨hi,hr⟩ := mem_Icc.mp hi
      have hh := (Nat.le_div_iff_mul_le hp).mp hr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hf _ (Nat.mul_pos hp hi) (by simpa [Nat.mul_comm] using hh),?_⟩,
        dvd_mul_right ..⟩
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    · intro _ _ _ _ he
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.eq_of_mul_eq_mul_left hq he)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  have h' := Nat.lt_mul_div_succ r hp
  exact h'.trans_le (Nat.mul_le_mul_left _ (by omega))

lemma cover (n p : ℕ) (hp : 0 < p) :
    (S n).card ≤ 1 + (n+2).primeCounting +
      p*((n+2).primeCounting + ∑ q ∈ (n+2).primesLE, (part n p q).card) := by
  let Q := (n+2).primesLE
  let A (q : ℕ) := (range (p*((part n p q).card+1))).image (q*·)
  have sub : S n ⊆ (insert 1 Q) ∪ Q.biUnion A := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := (memS ..).1 hv
    cases i with
    | zero => exact mem_union_left _ (mem_insert_self ..)
    | succ i =>
      by_cases h : (i+2).Prime
      · apply mem_union_left
        apply mem_insert_of_mem
        rw [xs,step,if_pos h]
        simp [Q,Nat.mem_primesLE,h,show i+2 ≤ n+2 by omega]
      obtain ⟨q,r,hq,hd,_,he,hf⟩ := driver i h
      have hqle := factors i _ (self_mem i) _ hq hd
      have hqQ : q ∈ Q := by simp [Q,Nat.mem_primesLE,hq,show q ≤ n+2 by omega]
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hqQ,mem_image.mpr ⟨r,
        mem_range.mpr (cofactor_bound hp hq.pos (fun j hj hr => Smono hi (hf j hj hr))),he.symm⟩⟩)
  have h1 : (insert 1 Q).card ≤ 1+Q.card := by have := card_insert_le 1 Q; omega
  have h2 : (Q.biUnion A).card ≤ p*(Q.card + ∑ q ∈ Q, (part n p q).card) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ q ∈ Q, p*((part n p q).card+1) := sum_le_sum fun q _ =>
        (card_image_le.trans_eq (card_range _))
      _ = _ := by rw [← mul_sum,sum_add_distrib]; simp [Nat.add_comm]
  have := (card_le_card sub).trans (card_union_le _ _)
  simpa only [Q, Nat.primesLE_card_eq_primeCounting] using
    this.trans (Nat.add_le_add h1 h2)

lemma square_le (a : ℕ) : (a+1)^2 ≤ 16*2^a := by
  by_cases ha : a < 2
  · interval_cases a <;> decide
  · have ha2 := le_of_not_gt ha
    clear ha
    induction a, ha2 using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ 2]; nlinarith [Nat.mul_le_mul_left a ha]

lemma prime_bound {l : ℕ} (hl : 1 ≤ l) : l*(2^l).primeCounting ≤ 133*2^l := by
  have hp (l : ℕ) (hl : 1 ≤ l) : (l:ℝ)*(Nat.primeCounting (2^l):ℝ) ≤
      4*(2:ℝ)^l + l*Real.sqrt ((2:ℝ)^l) := by
    have hh := Chebyshev.pi_le_log4_mul_div (x := ((2^l:ℕ):ℝ)) (by
      exact_mod_cast Nat.one_lt_pow (by omega : l ≠ 0) (by decide : 1 < 2))
    rw [Nat.floor_natCast] at hh
    push_cast at hh
    rw [Real.log_sqrt (by positivity), Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hh
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp [show (l:ℝ) ≠ 0 by positivity, hlog.ne'] at hh
    norm_num at hh
    linarith only [hh]
  have hs (l : ℕ) : (l+1)^2*(2^l).sqrt ≤ 128*2^l := by
    let a := l/2
    have h0 : 2*a ≤ l ∧ l ≤ 2*a+1 := by dsimp [a]; omega
    have h1 : (2^l).sqrt ≤ 2^(a+1) := by
      apply (Nat.sqrt_le_sqrt (Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ (a+1)*2 by omega))).trans
      rw [pow_mul, Nat.sqrt_eq']
    have h2 : (l+1)^2 ≤ 4*(a+1)^2 := by nlinarith [Nat.pow_le_pow_left (show l+1 ≤ 2*(a+1) by omega) 2]
    calc
      _ ≤ (4*(16*2^a))*2^(a+1) := Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_left 4 (square_le a))) h1
      _ = 128*2^(2*a) := by rw [two_mul, pow_add 2 a a, pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by decide) h0.1)

  have h := hp l hl
  have hroot : Real.sqrt ((2:ℝ)^l) ≤ ((2^l).sqrt:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' (2^l)).le
  have hs' := hs l
  have hnat : l*(2^l).primeCounting ≤ 4*2^l + l*((2^l).sqrt+1) := by
    exact_mod_cast (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg l)) _))
  have hlpow : l ≤ 2^l := Nat.lt_two_pow_self.le
  nlinarith [Nat.mul_le_mul_right (2^l).sqrt (show l ≤ (l+1)^2 by nlinarith)]

lemma factor_count {d t v : ℕ} (hd : 0 < d) (ht : 2^d ≤ t)
    (hv : 0 < v) (hb : v ≤ (2^(d*t))^2) : v.primeFactors.card ≤ 3*t := by
  let T := v.primeFactors.filter (2^d ≤ ·)
  have hprod : (2^d)^T.card ≤ ∏ q ∈ T, q := by
    simpa using (prod_le_prod' (s := T) (f := fun _ => 2^d) (g := id)
      (fun q hq => (mem_filter.mp hq).2))
  have hp := (prod_dvd_prod_of_subset T v.primeFactors id (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd v)
  have he := hprod.trans ((Nat.le_of_dvd hv hp).trans hb)
  rw [← pow_mul, ← pow_mul] at he
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hc : T.card ≤ 2*t := Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_comm t 2] using hh) hd
  have hsmall : (v.primeFactors.filter (fun q => ¬ 2^d ≤ q)).card ≤ t := by
    apply le_trans _ ht
    simpa using (card_le_card (t := range (2^d)) (fun q hq =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp hq).2)))
  have hsum := card_filter_add_card_filter_not (s := v.primeFactors) (p := (2^d ≤ ·))
  change T.card + _ = _ at hsum
  omega

lemma incidences {n p d t : ℕ} (hd : 0 < d) (ht : 2^d ≤ t) (hn : n+2 = 2^(d*t)) :
    ∑ q ∈ (n+2).primesLE, (part n p q).card ≤ (bad n p).card * (3*t) := by
  let Q := (n+2).primesLE
  have bound (v : ℕ) (hv : v ∈ bad n p) : (Q.filter (· ∣ v)).card ≤ 3*t := by
    obtain ⟨i,hi,he⟩ := (memS ..).1 (mem_filter.mp hv).1
    subst v
    have hsize := size i
    have hle : i+1 ≤ 2^(d*t) := by omega
    apply le_trans _ (factor_count hd ht (xpos i) (hsize.trans (Nat.pow_le_pow_left hle 2)))
    apply card_le_card
    intro q hq
    obtain ⟨hq,hdv⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hq).2,hdv,(xpos _).ne'⟩
  calc
    _ = ∑ v ∈ bad n p, (Q.filter (· ∣ v)).card := by
      simp only [part,card_eq_sum_ones,sum_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ bad n p, 3*t := sum_le_sum bound
    _ = _ := by simp

set_option maxRecDepth 4096 in
lemma hits (m : ℕ) (hm : 0 < m) : ∃ i, x i = m := by
  by_contra! missing
  have hm1 : m ≠ 1 := by intro h; exact missing 0 (h ▸ rfl)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  let d := 2000*(p+1)
  let t := 2^d+m+2
  let l := d*t
  let N := 2^l
  let n := N-2
  have hd : 0 < d := by dsimp [d]; omega
  have ht : 2^d ≤ t := by dsimp only [t]; omega
  have ht1 : 0 < t := by dsimp only [t]; exact Nat.succ_pos _
  have hl : 0 < l := Nat.mul_pos hd ht1
  have hN : 2 ≤ N := Nat.one_lt_pow (by omega) (by decide : 1 < 2)
  have hn : n+2 = N := by dsimp [n]; omega
  let P := N.primeCounting
  let B := (bad n p).card
  have hB : B ≤ P + m := by
    have hb := bad_bound hp hm (Nat.minFac_dvd m) missing n
    rw [hn] at hb
    exact hb
  have hC := cover n p hp.pos
  have hI := incidences (p := p) hd ht hn
  rw [cardS, hn] at hC
  rw [hn] at hI
  change _ ≤ B*(3*t) at hI
  change n+1 ≤ 1+P+p*(P+_) at hC
  have hh : N ≤ 2+P+p*(P+B*(3*t)) := by
    have hh := Nat.mul_le_mul_left p (Nat.add_le_add_left hI P)
    omega
  have hpi : l*P ≤ 133*N := prime_bound hl
  have hml : m ≤ l := by
    apply le_trans _ (Nat.le_mul_of_pos_left t hd)
    exact (Nat.le_add_left m (2^d)).trans (Nat.le_add_right _ 2)
  have hs := square_le l
  change (l+1)^2 ≤ 16*N at hs
  have hmN : l*m ≤ 16*N := by nlinarith [Nat.mul_le_mul_left l hml]
  have hBN : l*B ≤ 149*N := by nlinarith [Nat.mul_le_mul_left l hB]
  have hlN : l ≤ N := Nat.lt_two_pow_self.le
  have hP : t*P ≤ 133*N := by
    have htL : t ≤ l := Nat.le_mul_of_pos_left _ hd
    exact (Nat.mul_le_mul_right P htL).trans hpi
  have hbd : t*(d*B) ≤ 149*N := by simpa only [l,mul_assoc,mul_left_comm,mul_comm] using hBN
  have h1000 : 2000*(p+1)*(t*B) ≤ 149*N := by simpa only [d,mul_assoc,mul_left_comm,mul_comm] using hbd
  have hPL : 2000*(p+1)*P ≤ 133*N := by
    exact (Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right d ht1)).trans hpi
  have h4 : 4 ≤ N := by
    change 2^2 ≤ 2^l
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (show 2 ≤ t from Nat.le_add_left 2 _) (Nat.le_mul_of_pos_left t hd)
  nlinarith only [h1000,hPL,h4,Nat.mul_le_mul_left 2000 hh,Nat.zero_le (t*B)]

end OMAproof

open OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a257405.main := by
    constructor
    · intro n hn
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hn)
      exact axis i ▸ xpos i
    constructor
    · intro n hn k hk he
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hn)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hk)
      rw [axis,axis] at he
      exact congrArg Nat.succ (xinj he)
    · intro m hm
      obtain ⟨i,hi⟩ := hits m hm
      exact ⟨i+1,Nat.succ_pos _,(axis i).trans hi⟩
