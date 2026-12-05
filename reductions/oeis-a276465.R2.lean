import OMAStatements.S_oeis_a276465

/-! Prime-gap bounds, finiteness at fixed divisor count, exclusion of prime powers, and
absolute bounds on the two least prime factors of any integral decimal divisor sum. -/
namespace OMA.DecimalDivisors
open OMA.S_oeis_a276465


lemma width_mono {d n : ℕ} (h : d ≤ n) : (Nat.digits 10 d).length ≤ (Nat.digits 10 n).length :=
  Nat.le_length_digits_le 10 d n h

lemma split_pow {h L : ℕ} (hh : h ≤ L) : (10:ℕ)^L = 10^(L-h)*10^h := by
  rw [← pow_add, Nat.sub_add_cancel hh]

lemma weight_lt {d L : ℕ} (h : (Nat.digits 10 d).length ≤ L) : (d * 10^(L - (Nat.digits 10 d).length)) < 10^L := by
  rw [split_pow h,mul_comm (10^(L-(Nat.digits 10 d).length))]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) (by positivity)

lemma total_eq (n : ℕ) : ((∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) : ℚ) = S n * 10^(Nat.digits 10 n).length := by
  unfold S
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := width_mono (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
  have hpow : (10:ℚ)^(Nat.digits 10 n).length = 10^((Nat.digits 10 n).length-(Nat.digits 10 d).length)*10^(Nat.digits 10 d).length := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  simp only [frac]
  change _ = (d:ℚ)/10^(Nat.digits 10 d).length * 10^(Nat.digits 10 n).length
  rw [hpow]
  field_simp

lemma integral_iff (n : ℕ) : (∃ z : ℤ, S n = z) ↔ 10^(Nat.digits 10 n).length ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) := by
  have he := total_eq n
  constructor
  · rintro ⟨z,hz⟩
    have hnon : 0 ≤ z := by
      have hS : 0 ≤ S n := by unfold S; apply Finset.sum_nonneg; intro d hd; unfold frac; positivity
      rw [hz] at hS
      exact_mod_cast hS
    refine ⟨z.toNat,?_⟩
    rw [hz,mul_comm] at he
    have hz' : (z:ℚ) = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hnon).symm
    rw [hz'] at he
    exact_mod_cast he
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz] at he
    push_cast at he
    change S n = (z:ℚ)
    apply (mul_right_cancel₀ (show (10:ℚ)^(Nat.digits 10 n).length ≠ 0 by positivity))
    simpa only [mul_comm] using he.symm

lemma short_complement {b d n : ℕ} (hb : b ∣ n) (hd : d ∣ n) (hn : 0 < n)
    (hbad : ¬ b ∣ d) : d ≤ n / b.minFac := by
  let c := n/d
  have hc : d*c=n := Nat.mul_div_cancel' hd
  have hcop : ¬ b.Coprime c := by
    intro h
    exact hbad (h.dvd_of_dvd_mul_right (hc ▸ hb))
  have hg : 2 ≤ b.gcd c := by
    have hpos : 0 < b.gcd c := Nat.gcd_pos_of_pos_left c (Nat.pos_of_dvd_of_pos hb hn)
    change b.gcd c ≠ 1 at hcop
    omega
  have hq := Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_left b c)
  have hcpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at hc
    omega
  have hqc := hq.trans (Nat.le_of_dvd hcpos (Nat.gcd_dvd_right b c))
  exact (Nat.le_div_iff_mul_le (Nat.minFac_pos b)).mpr (hc ▸ Nat.mul_le_mul_left d hqc)

theorem prime_gap_bound {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hc : b.Coprime 10)
    (hi : ∃ z : ℤ, S (a*b) = z) : b.minFac < 10*a*a.divisors.card := by
  let n := a*b
  have hn : 0 < n := Nat.mul_pos ha (by omega)
  have hbn : b ∣ n := dvd_mul_left b a
  let L := (Nat.digits 10 n).length
  let h := (Nat.digits 10 (n/b.minFac)).length
  have hh : h ≤ L := width_mono (Nat.div_le_self _ _)
  let T := n.divisors.filter (fun d => b ∣ d)
  let U := ∑ d ∈ T, (d * 10^(L - (Nat.digits 10 d).length))
  have hmem : n ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,hbn⟩
  have hU : 0 < U := by
    apply Finset.sum_pos _ ⟨n,hmem⟩
    intro d hd
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn) (by positivity)
  have hbU : b ∣ U := by
    apply Finset.dvd_sum
    intro d hd
    exact dvd_mul_of_dvd_left (Finset.mem_filter.mp hd).2 _
  have hRest : 10^(L-h) ∣ ∑ d ∈ n.divisors with ¬ b ∣ d, (d * 10^(L - (Nat.digits 10 d).length)) := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd,hnot⟩ := Finset.mem_filter.mp hd
    have hsmall : (Nat.digits 10 d).length ≤ h := width_mono (short_complement hbn (Nat.dvd_of_mem_divisors hd) hn hnot)
    exact dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega : L-h ≤ L-(Nat.digits 10 d).length)) d
  have hAll : 10^(L-h) ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) :=
    (pow_dvd_pow 10 (Nat.sub_le L h)).trans ((integral_iff n).mp hi)
  have h10U : 10^(L-h) ∣ U := by
    apply (Nat.dvd_add_iff_left hRest).mpr
    simpa only [U,T,Finset.sum_filter_add_sum_filter_not] using (show 10^(L-h) ∣ ∑ d ∈ n.divisors, (d * 10^(L - (Nat.digits 10 d).length)) from hAll)
  have hLow := Nat.le_of_dvd hU ((hc.pow_right (L-h)).mul_dvd_of_dvd_of_dvd hbU h10U)
  have hUpper : U < T.card * 10^L := by
    calc U < ∑ _d ∈ T, 10^L := by
           apply Finset.sum_lt_sum_of_nonempty ⟨n,hmem⟩
           intro d hd
           exact weight_lt (width_mono (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)))
         _ = _ := by simp
  have hbound := hLow.trans_lt hUpper
  rw [split_pow hh] at hbound
  have hmid : b < T.card*10^h := by
    apply (Nat.mul_lt_mul_right (show 0 < 10^(L-h) by positivity)).mp
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hbound
  have hCard : T.card ≤ a.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun d => d/b)
    · intro d hd
      obtain ⟨hdiv,hbd⟩ := Finset.mem_filter.mp hd
      apply Nat.mem_divisors.mpr
      refine ⟨?_,ha.ne'⟩
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < b by omega)
      rw [Nat.mul_div_cancel' hbd, mul_comm b a]
      exact Nat.dvd_of_mem_divisors hdiv
    · intro d hd e he hde
      have hd' := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      have he' := Nat.mul_div_cancel' (Finset.mem_filter.mp he).2
      change d/b = e/b at hde
      exact hd'.symm.trans ((congrArg (fun x : ℕ => b*x) hde).trans he')
  have hqn : b.minFac ∣ n := (Nat.minFac_dvd b).trans hbn
  have hnqpos : 0 < n/b.minFac := Nat.div_pos (Nat.le_of_dvd hn hqn) (Nat.minFac_pos b)
  have hpow := Nat.base_pow_length_digits_le 10 (n/b.minFac) (by decide) hnqpos.ne'
  change 10^h ≤ 10*(n/b.minFac) at hpow
  have hfinal := Nat.mul_lt_mul_of_pos_right (hmid.trans_le (Nat.mul_le_mul hCard hpow)) (Nat.minFac_pos b)
  have hmul := Nat.div_mul_cancel hqn
  calc b.minFac < 10*a*a.divisors.card := by
         apply (Nat.mul_lt_mul_right (by omega : 0 < b)).mp
         calc b.minFac*b = b*b.minFac := Nat.mul_comm _ _
              _ < a.divisors.card*(10*(n/b.minFac))*b.minFac := hfinal
              _ = 10*a*a.divisors.card*b := by
                 calc _ = 10*a.divisors.card*((n/b.minFac)*b.minFac) := by ring
                      _ = _ := by rw [hmul]; dsimp [n]; ring


/-- All prime factors are bounded relative to the product already removed, even
when a factor 2 or 5 prevents cancellation against the decimal denominator. -/
theorem next_prime_bound {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (hi : ∃ z : ℤ, S (a*b) = z) : b.minFac ≤ 10*a*a.divisors.card := by
  by_cases h : b.Coprime 10
  · exact (prime_gap_bound ha hb h hi).le
  · obtain ⟨p,hp,hpb,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hsmall := (Nat.minFac_le_of_dvd hp.two_le hpb).trans (Nat.le_of_dvd (by decide : 0 < 10) hpt)
    have hcard : 0 < a.divisors.card := Finset.card_pos.mpr ⟨a, Nat.mem_divisors.mpr ⟨dvd_refl a,ha.ne'⟩⟩
    exact hsmall.trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr ha.ne',Nat.mul_le_mul (show 1 ≤ a by omega) (show 1 ≤ a.divisors.card by omega)])

/-- An explicit cutoff when a bound on the number of remaining factors is known. -/
lemma cap_mono (k : ℕ) : Monotone ((fun t : ℕ => 10*t^3)^[k]) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro u v h
    exact ih (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h 3))

lemma le_cap (k a : ℕ) : a ≤ (fun t : ℕ => 10*t^3)^[k] a := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans _ (ih (10*a^3))
    have h : a ≤ a^3 := Nat.le_self_pow (by decide) a
    omega

lemma card_increases {a p : ℕ} (ha : 0 < a) (hp : 1 < p) :
    a.divisors.card < (a*p).divisors.card := by
  have hlt : a < a*p := by nlinarith
  have hn : a*p ≠ 0 := by omega
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Nat.divisors_subset_of_dvd hn (dvd_mul_right a p)) |>.mpr ?_
  refine ⟨a*p,Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩,?_⟩
  intro hmem
  exact (not_le_of_gt hlt) (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hmem))

theorem bounded_completion (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : ∃ z : ℤ, S (a*b) = z) (hcard : (a*b).divisors.card ≤ a.divisors.card+k) :
    a*b ≤ (fun t : ℕ => 10*t^3)^[k] a := by
  induction k generalizing a b with
  | zero =>
    by_cases he : b=1
    · simp only [he,mul_one,Function.iterate_zero_apply,le_refl]
    · have h := card_increases ha (show 1 < b by omega)
      omega
  | succ k ih =>
    by_cases he : b=1
    · simpa only [he,mul_one] using le_cap (k+1) a
    let p := b.minFac
    have hp : 1 < p := (Nat.minFac_prime he).one_lt
    have hpn := Nat.minFac_dvd b
    let c := b/p
    have heq : (a*p)*c=a*b := by dsimp [c,p]; rw [Nat.mul_assoc,Nat.mul_div_cancel' hpn]
    have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hb hpn) (by omega)
    have hless := card_increases ha hp
    have hnext : a*p ≤ 10*a^3 := by
      have hh := (next_prime_bound ha (show 1<b by omega) hi).trans (Nat.mul_le_mul_left (10*a) (Nat.card_divisors_le_self a))
      change p ≤ 10*a*a at hh
      calc a*p ≤ a*(10*a*a) := Nat.mul_le_mul_left a hh
           _ = _ := by ring
    have hs := ih (Nat.mul_pos ha hp.le) hc (heq.symm ▸ hi)
      (show ((a*p)*c).divisors.card ≤ (a*p).divisors.card+k by rw [heq]; omega)
    exact heq ▸ hs.trans (cap_mono k hnext)

theorem bounded_divisor_solutions_finite (T : ℕ) :
    {n : ℕ | 0 < n ∧ n.divisors.card ≤ T ∧ ∃ z : ℤ, S n = z}.Finite := by
  apply (Set.finite_Iic ((fun t : ℕ => 10*t^3)^[T] 1)).subset
  rintro n ⟨hn,ht,hi⟩
  have h := bounded_completion T (a:=1) (b:=n) (by decide) hn (by simpa using hi)
    (by simpa using (show n.divisors.card ≤ 1+T by omega))
  change n ≤ (fun t : ℕ => 10*t^3)^[T] 1
  simpa only [one_mul] using h

/-- Decimal length determines one switch per multiplier as u traverses a decade. -/
lemma decimal_column {u b d h W : ℕ} (ulo : 10^b ≤ u) (uhi : u < 10^b * 10)
    (dlo : 10^h ≤ d) (dhi : d < 10^(h+1)) :
    (u*d < 10^b*10^(h+1) ∧
      10^(b+W-(Nat.digits 10 (u*d)).length) = (10:ℕ)^(W-(h+1))) ∨
    (10^b*10^(h+1) ≤ u*d ∧
      10^(b+W-(Nat.digits 10 (u*d)).length) = (10:ℕ)^(W-(h+2))) := by
  have len {j : ℕ} (lo : 10^b*10^j ≤ u*d) (hi : u*d < 10^b*10^(j+1)) :
      (Nat.digits 10 (u*d)).length = b+j+1 := by
    rw [← pow_add] at lo hi
    have h₁ := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lo
    have h₂ := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hi
    omega
  by_cases cut : u*d < 10^b*10^(h+1)
  · left
    refine ⟨cut,?_⟩
    rw [len (Nat.mul_le_mul ulo dlo) cut]
    congr 1
    omega
  · right
    refine ⟨by omega,?_⟩
    have upper : u*d < 10^b*10^((h+1)+1) := by
      calc u*d < (10^b*10)*10^(h+1) := Nat.mul_lt_mul'' uhi dhi
           _ = _ := by rw [pow_succ (10:ℕ) (h+1)]; ring
    rw [len (Nat.le_of_not_gt cut) upper]
    congr 1
    omega

lemma decimal_weight {u b d h W : ℕ} (ulo : 10^b ≤ u) (uhi : u < 10^b*10)
    (dlo : 10^h ≤ d) (dhi : d < 10^(h+1)) :
    10^(b+W-(Nat.digits 10 (u*d)).length) =
      (if u*d < 10^b*10^(h+1) then 10^(W-(h+1)) else 10^(W-(h+2)) : ℕ) := by
  rcases decimal_column (W:=W) ulo uhi dlo dhi with h|h
  · rw [if_pos h.1]; exact h.2
  · rw [if_neg (Nat.not_lt.mpr h.1)]; exact h.2

/-- Divisors divisible by u in u*a are exactly u times the divisors of a. -/
lemma multiple_divisors (u a : ℕ) (hu : 0<u) :
    (u*a).divisors.filter (fun d => u ∣ d) = a.divisors.image (fun i => u*i) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,hn⟩,i,rfl⟩
    exact ⟨i,⟨Nat.dvd_of_mul_dvd_mul_left hu hd,by aesop⟩,rfl⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left u hi,Nat.mul_ne_zero hu.ne' ha⟩,dvd_mul_right u i⟩

lemma digit_gap {d n H : ℕ} (hd : 0<d) (hs : 10^H*d ≤ n) :
    (Nat.digits 10 d).length + H ≤ (Nat.digits 10 n).length := by
  have hpos : 0 < (Nat.digits 10 d).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr (by simpa using (show 1≤d by omega))
  obtain ⟨k,hk⟩ : ∃ k, (Nat.digits 10 d).length = k+1 :=
    ⟨(Nat.digits 10 d).length-1,by omega⟩
  have lo : 10^k ≤ d := (Nat.lt_digits_length_iff (by decide : 1<10) _).mp (by omega)
  have lo' : 10^(H+k) ≤ n := by rw [pow_add]; exact (Nat.mul_le_mul_left _ lo).trans hs
  have hh := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lo'
  omega

/-- At the true decimal scale, all divisors at most n/10^H disappear modulo r^H.
The factor on the left accounts for any extra places in the chosen common scale L. -/
lemma top_window {u p E r H L : ℕ} (hp : p.Prime) (hu : 0<u) (hr : r ∣ 10)
    (hc : r.Coprime u) (hscale : H ≤ (Nat.digits 10 (u*p^E)).length)
    (hL : (Nat.digits 10 (u*p^E)).length ≤ L)
    (small : ∀ d, d ∣ u*p^E → ¬ u ∣ d → 10^H*d ≤ u*p^E)
    (hi : ∃ z : ℤ, S (u*p^E) = z) :
    r^H*10^(L-(Nat.digits 10 (u*p^E)).length) ∣
      ∑ j ∈ Finset.range (E+1), p^j*10^(L-(Nat.digits 10 (u*p^j)).length) := by
  let n := u*p^E
  let w := (Nat.digits 10 n).length
  let f := fun d : ℕ => d*10^(w-(Nat.digits 10 d).length)
  have hn : 0<n := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmod : r^H ∣ 10^H := pow_dvd_pow_of_dvd hr _
  have ha : r^H ∣ ∑ d ∈ n.divisors, f d :=
    hmod.trans ((pow_dvd_pow 10 hscale).trans ((integral_iff n).mp hi))
  have hRest : r^H ∣ ∑ d ∈ n.divisors with ¬ u ∣ d, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd,hnot⟩ := Finset.mem_filter.mp hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hh := digit_gap (Nat.pos_of_dvd_of_pos hdn hn) (small d hdn hnot)
    change (Nat.digits 10 d).length + H ≤ w at hh
    exact hmod.trans (dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega : H ≤ w-(Nat.digits 10 d).length)) _)
  have ht : r^H ∣ ∑ d ∈ n.divisors with u ∣ d, f d := by
    apply (Nat.dvd_add_iff_left hRest).mpr
    simpa only [Finset.sum_filter_add_sum_filter_not] using ha
  change r^H ∣ ∑ d ∈ (u*p^E).divisors.filter (fun d => u ∣ d), f d at ht
  rw [multiple_divisors u _ hu,Finset.sum_image (by intro x hx y hy hxy; exact Nat.eq_of_mul_eq_mul_left hu hxy),
    Nat.sum_divisors_prime_pow hp] at ht
  have core : r^H ∣ ∑ j ∈ Finset.range (E+1), p^j*10^(w-(Nat.digits 10 (u*p^j)).length) := by
    apply (hc.pow_left H).dvd_of_dvd_mul_left
    rw [Finset.mul_sum]
    simpa only [f,mul_assoc] using ht
  have scaled := Nat.mul_dvd_mul_right core (10^(L-w))
  rw [Finset.sum_mul] at scaled
  convert scaled using 1
  apply Finset.sum_congr rfl
  intro j hj
  have hle := width_mono (Nat.mul_le_mul_left u (Nat.pow_le_pow_right hp.pos (show j≤E by simpa using (Finset.mem_range.mp hj))))
  change (Nat.digits 10 (u*p^j)).length ≤ w at hle
  change w ≤ L at hL
  rw [Nat.mul_assoc,← pow_add]
  congr 2
  omega

lemma digit_decade {u : ℕ} (hu : 0<u) : ∃ b : ℕ, 10^b ≤ u ∧ u < 10^b*10 := by
  have hw : 0 < (Nat.digits 10 u).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr (by simpa using (show 1 ≤ u by omega))
  let b := (Nat.digits 10 u).length-1
  have h : (Nat.digits 10 u).length = b+1 := by dsimp [b]; omega
  refine ⟨b,(Nat.lt_digits_length_iff (by decide : 1<10) _).mp (by omega),?_⟩
  simpa only [h,pow_succ] using Nat.lt_base_pow_length_digits (m:=u) (by decide : 1<10)

lemma window_contradiction {u p E r H W : ℕ} (hp : p.Prime) (hu : 0<u) (hr : r ∣ 10)
    (hc : r.Coprime u) (hs : 10^H ≤ u*p^E) (hpE : 10*p^E ≤ 10^W)
    (small : ∀ d, d ∣ u*p^E → ¬ u ∣ d → 10^H*d ≤ u*p^E)
    (window : ∀ u b : ℕ, 10^b ≤ u → u < 10^b*10 →
      ¬ r^H*10^(b+W-(Nat.digits 10 (u*p^E)).length) ∣
        ∑ j ∈ Finset.range (E+1), p^j*10^(b+W-(Nat.digits 10 (u*p^j)).length)) :
    ¬ ∃ z : ℤ, S (u*p^E) = z := by
  intro hi
  obtain ⟨b,lo,up⟩ := digit_decade hu
  have scale := ((Nat.lt_digits_length_iff (by decide : 1<10) _).mpr hs).le
  have hL : (Nat.digits 10 (u*p^E)).length ≤ b+W := by
    apply (Nat.digits_length_le_iff (by decide : 1<10) _).mpr
    rw [pow_add]
    calc u*p^E < (10^b*10)*p^E := Nat.mul_lt_mul_of_pos_right up (pow_pos hp.pos _)
         _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpE
  exact window _ _ lo up (top_window hp hu hr hc scale hL small hi)

private theorem all_windows2 (e : ℕ) (he : e≤7) (u b : ℕ) (lo : 10^b≤u) (up : u<10^b*10) :
    ¬ (if e=7 then 5 else 10)^2 * 10^(b+4-(Nat.digits 10 (u*2^e)).length) ∣
      ∑ j ∈ Finset.range (e+1), 2^j*10^(b+4-(Nat.digits 10 (u*2^j)).length) := by
  intro bad
  have c0 : 10^(b+4-(Nat.digits 10 (u*1)).length) =
      (if u*1 < 10^b*10 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c1 : 10^(b+4-(Nat.digits 10 (u*2)).length) =
      (if u*2 < 10^b*10 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c2 : 10^(b+4-(Nat.digits 10 (u*4)).length) =
      (if u*4 < 10^b*10 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c3 : 10^(b+4-(Nat.digits 10 (u*8)).length) =
      (if u*8 < 10^b*10 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c4 : 10^(b+4-(Nat.digits 10 (u*16)).length) =
      (if u*16 < 10^b*100 then 100 else 10 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  have c5 : 10^(b+4-(Nat.digits 10 (u*32)).length) =
      (if u*32 < 10^b*100 then 100 else 10 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  have c6 : 10^(b+4-(Nat.digits 10 (u*64)).length) =
      (if u*64 < 10^b*100 then 100 else 10 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  have c7 : 10^(b+4-(Nat.digits 10 (u*128)).length) =
      (if u*128 < 10^b*1000 then 10 else 1 : ℕ) :=
    decimal_weight (h:=2) lo up (by decide) (by decide)
  simp only [mul_one] at c0
  interval_cases e <;> norm_num [Finset.sum_range_succ] at bad <;>
    simp only [c0, c1, c2, c3, c4, c5, c6, c7] at bad <;>
    split_ifs at bad <;> norm_num at bad <;> omega

private theorem all_windows3 (e : ℕ) (he : e≤3) (u b : ℕ) (lo : 10^b≤u) (up : u<10^b*10) :
    ¬ (if e=3 then 10 else 10)^1 * 10^(b+3-(Nat.digits 10 (u*3^e)).length) ∣
      ∑ j ∈ Finset.range (e+1), 3^j*10^(b+3-(Nat.digits 10 (u*3^j)).length) := by
  intro bad
  have c0 : 10^(b+3-(Nat.digits 10 (u*1)).length) =
      (if u*1 < 10^b*10 then 100 else 10 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c1 : 10^(b+3-(Nat.digits 10 (u*3)).length) =
      (if u*3 < 10^b*10 then 100 else 10 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c2 : 10^(b+3-(Nat.digits 10 (u*9)).length) =
      (if u*9 < 10^b*10 then 100 else 10 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c3 : 10^(b+3-(Nat.digits 10 (u*27)).length) =
      (if u*27 < 10^b*100 then 10 else 1 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  simp only [mul_one] at c0
  interval_cases e <;> norm_num [Finset.sum_range_succ] at bad <;>
    simp only [c0, c1, c2, c3] at bad <;>
    split_ifs at bad <;> norm_num at bad
  omega

private theorem all_windows5 (e : ℕ) (he : e≤6) (u b : ℕ) (lo : 10^b≤u) (up : u<10^b*10) :
    ¬ (if e=6 then 2 else 10)^4 * 10^(b+6-(Nat.digits 10 (u*5^e)).length) ∣
      ∑ j ∈ Finset.range (e+1), 5^j*10^(b+6-(Nat.digits 10 (u*5^j)).length) := by
  intro bad
  have c0 : 10^(b+6-(Nat.digits 10 (u*1)).length) =
      (if u*1 < 10^b*10 then 100000 else 10000 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c1 : 10^(b+6-(Nat.digits 10 (u*5)).length) =
      (if u*5 < 10^b*10 then 100000 else 10000 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c2 : 10^(b+6-(Nat.digits 10 (u*25)).length) =
      (if u*25 < 10^b*100 then 10000 else 1000 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  have c3 : 10^(b+6-(Nat.digits 10 (u*125)).length) =
      (if u*125 < 10^b*1000 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=2) lo up (by decide) (by decide)
  have c4 : 10^(b+6-(Nat.digits 10 (u*625)).length) =
      (if u*625 < 10^b*1000 then 1000 else 100 : ℕ) :=
    decimal_weight (h:=2) lo up (by decide) (by decide)
  have c5 : 10^(b+6-(Nat.digits 10 (u*3125)).length) =
      (if u*3125 < 10^b*10000 then 100 else 10 : ℕ) :=
    decimal_weight (h:=3) lo up (by decide) (by decide)
  have c6 : 10^(b+6-(Nat.digits 10 (u*15625)).length) =
      (if u*15625 < 10^b*100000 then 10 else 1 : ℕ) :=
    decimal_weight (h:=4) lo up (by decide) (by decide)
  simp only [mul_one] at c0
  interval_cases e <;> norm_num [Finset.sum_range_succ] at bad <;>
    simp only [c0, c1, c2, c3, c4, c5, c6] at bad <;>
    split_ifs at bad <;> norm_num at bad <;> omega

private theorem all_windows7 (e : ℕ) (he : e≤2) (u b : ℕ) (lo : 10^b≤u) (up : u<10^b*10) :
    ¬ (if e=2 then 10 else 10)^1 * 10^(b+3-(Nat.digits 10 (u*7^e)).length) ∣
      ∑ j ∈ Finset.range (e+1), 7^j*10^(b+3-(Nat.digits 10 (u*7^j)).length) := by
  intro bad
  have c0 : 10^(b+3-(Nat.digits 10 (u*1)).length) =
      (if u*1 < 10^b*10 then 100 else 10 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c1 : 10^(b+3-(Nat.digits 10 (u*7)).length) =
      (if u*7 < 10^b*10 then 100 else 10 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c2 : 10^(b+3-(Nat.digits 10 (u*49)).length) =
      (if u*49 < 10^b*100 then 10 else 1 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  simp only [mul_one] at c0
  interval_cases e <;> norm_num [Finset.sum_range_succ] at bad <;>
    simp only [c0, c1, c2] at bad <;>
    split_ifs at bad <;> norm_num at bad

lemma omitted_divisor {a B d p E s H : ℕ} (hp : p.Prime) (hB : 0<B)
    (ha : a=B*p^s) (hq : B=1 ∨ 10^H ≤ B.minFac) (hsize : 10^H ≤ p^E)
    (hd : d ∣ a*p^E) (hnot : ¬ a ∣ d) : 10^H*d ≤ a*p^E := by
  have hn : a*p^E = B*p^(s+E) := by simp [ha,pow_add,Nat.mul_assoc]
  by_cases hdb : B ∣ d
  · obtain ⟨i,rfl⟩ := hdb
    rw [hn] at hd
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hB hd)
    have hjs : j ≤ s := by
      by_contra! h
      exact hnot (ha ▸ Nat.mul_dvd_mul_left B (pow_dvd_pow p h.le))
    have hle : B*p^j ≤ a := ha ▸ Nat.mul_le_mul_left B (Nat.pow_le_pow_right hp.pos hjs)
    calc 10^H*(B*p^j) ≤ p^E*a := Nat.mul_le_mul hsize hle
         _ = _ := Nat.mul_comm _ _
  · rcases hq with rfl|hq
    · exact (hdb (one_dvd _)).elim
    have hbn : B ∣ a*p^E := hn ▸ dvd_mul_right _ _
    have hnpos : 0 < a*p^E := hn ▸ Nat.mul_pos hB (pow_pos hp.pos _)
    have hshort := short_complement hbn hd hnpos hdb
    calc 10^H*d ≤ B.minFac*d := Nat.mul_le_mul_right _ hq
         _ = d*B.minFac := Nat.mul_comm _ _
         _ ≤ a*p^E := (Nat.le_div_iff_mul_le (Nat.minFac_pos B)).mp hshort

lemma long_exponent {p r H E W B s : ℕ} (hp : p.Prime) (hB : 0<B)
    (hr : r ∣ 10) (hc : r.Coprime (B*p^s)) (hq : B=1 ∨ 10^H ≤ B.minFac)
    (hsize : 10^H ≤ p^E) (hpE : 10*p^E ≤ 10^W)
    (window : ∀ u b : ℕ, 10^b ≤ u → u < 10^b*10 →
      ¬ r^H*10^(b+W-(Nat.digits 10 (u*p^E)).length) ∣
        ∑ j ∈ Finset.range (E+1), p^j*10^(b+W-(Nat.digits 10 (u*p^j)).length)) :
    ¬ ∃ z : ℤ, S (B*p^(s+E)) = z := by
  have hu := Nat.mul_pos hB (pow_pos hp.pos s)
  rw [pow_add,← Nat.mul_assoc]
  apply window_contradiction hp hu hr hc (hsize.trans (Nat.le_mul_of_pos_left _ hu)) hpE
  · exact fun d => omitted_divisor hp hB rfl hq hsize
  · exact window

lemma second_prime_bound {p r E W H B e : ℕ} (hp : p.Prime) (hB : 1<B)
    (hr : r ∣ 10) (hc : r.Coprime p) (hsize : 10^H ≤ p^E)
    (hmod : 10 ≤ 10^H) (hpE : 10*p^E ≤ 10^W)
    (windows : ∀ j ≤ E, ∀ u b : ℕ, 10^b ≤ u → u < 10^b*10 →
      ¬ (if j=E then r else 10)^H*10^(b+W-(Nat.digits 10 (u*p^j)).length) ∣
        ∑ i ∈ Finset.range (j+1), p^i*10^(b+W-(Nat.digits 10 (u*p^i)).length))
    (hi : ∃ z : ℤ, S (p^e*B) = z) : B.minFac < 10^H := by
  by_contra! hq
  have hcop : Nat.Coprime 10 B := by
    by_contra h
    obtain ⟨q,hh,hqt,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hmn := Nat.minFac_le_of_dvd hh.two_le hqb
    have hle := Nat.le_of_dvd (by decide : 0<10) hqt
    have hne : q ≠ 10 := by rintro rfl; norm_num at hh
    omega
  rw [Nat.mul_comm] at hi
  by_cases he : e<E
  · have hunit : 10^H ≤ B*p^e := hq.trans ((Nat.minFac_le (by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))
    have up := (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hp.pos he.le)).trans hpE
    apply window_contradiction hp (by omega : 0<B) (dvd_refl 10) hcop hunit up _ _ hi
    · intro d hd hnd
      have hh := short_complement (dvd_mul_right B (p^e)) hd (Nat.mul_pos (by omega) (pow_pos hp.pos _)) hnd
      calc 10^H*d ≤ d*B.minFac := (Nat.mul_le_mul_right _ hq).trans_eq (Nat.mul_comm _ _)
           _ ≤ _ := (Nat.le_div_iff_mul_le (Nat.minFac_pos B)).mp hh
    · simpa only [if_neg he.ne] using windows e he.le
  · obtain ⟨s,rfl⟩ : ∃ s, e=s+E := ⟨e-E,by omega⟩
    have hcop' := (Nat.Coprime.of_dvd_left hr hcop).mul_right (hc.pow_right s)
    exact long_exponent hp (by omega) hr hcop' (Or.inr hq) hsize hpE
      (by simpa using windows E le_rfl) hi

private theorem exclude2 (e : ℕ) : ¬ ∃ z : ℤ, S (2^e) = z := by
  by_cases h : e < 7
  · interval_cases e <;> rw [integral_iff] <;> decide +kernel
  obtain ⟨s,rfl⟩ : ∃ s, e=s+7 := ⟨e-7,by omega⟩
  have hc : Nat.Coprime 5 (1*2^s) := by
    simpa only [one_mul] using (show Nat.Coprime 5 2 by decide).pow_right s
  simpa only [one_mul] using long_exponent (p:=2) (H:=2) (W:=4) (E:=7)
    (by decide) (by decide) (by decide) hc (Or.inl rfl) (by decide) (by decide)
    (by simpa using all_windows2 7 le_rfl)

private theorem exclude3 (e : ℕ) : ¬ ∃ z : ℤ, S (3^e) = z := by
  by_cases h : e < 3
  · interval_cases e <;> rw [integral_iff] <;> decide +kernel
  obtain ⟨s,rfl⟩ : ∃ s, e=s+3 := ⟨e-3,by omega⟩
  have hc : Nat.Coprime 10 (1*3^s) := by
    simpa only [one_mul] using (show Nat.Coprime 10 3 by decide).pow_right s
  simpa only [one_mul] using long_exponent (p:=3) (H:=1) (W:=3) (E:=3)
    (by decide) (by decide) (by decide) hc (Or.inl rfl) (by decide) (by decide)
    (by simpa using all_windows3 3 le_rfl)

private theorem exclude5 (e : ℕ) : ¬ ∃ z : ℤ, S (5^e) = z := by
  by_cases h : e < 6
  · interval_cases e <;> rw [integral_iff] <;> decide +kernel
  obtain ⟨s,rfl⟩ : ∃ s, e=s+6 := ⟨e-6,by omega⟩
  have hc : Nat.Coprime 2 (1*5^s) := by
    simpa only [one_mul] using (show Nat.Coprime 2 5 by decide).pow_right s
  simpa only [one_mul] using long_exponent (p:=5) (H:=4) (W:=6) (E:=6)
    (by decide) (by decide) (by decide) hc (Or.inl rfl) (by decide) (by decide)
    (by simpa using all_windows5 6 le_rfl)

private theorem exclude7 (e : ℕ) : ¬ ∃ z : ℤ, S (7^e) = z := by
  by_cases h : e < 2
  · interval_cases e <;> rw [integral_iff] <;> decide +kernel
  obtain ⟨s,rfl⟩ : ∃ s, e=s+2 := ⟨e-2,by omega⟩
  have hc : Nat.Coprime 10 (1*7^s) := by
    simpa only [one_mul] using (show Nat.Coprime 10 7 by decide).pow_right s
  simpa only [one_mul] using long_exponent (p:=7) (H:=1) (W:=3) (E:=2)
    (by decide) (by decide) (by decide) hc (Or.inl rfl) (by decide) (by decide)
    (by simpa using all_windows7 2 le_rfl)

/-- No prime power, regardless of the exponent, has integral decimal divisor sum. -/
theorem prime_power_nonintegral {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ ∃ z : ℤ, S (p^e) = z := by
  intro hi
  cases e with
  | zero => exact exclude2 0 (by simpa using hi)
  | succ e =>
    have hgt : 1 < p^(e+1) := Nat.one_lt_pow (by omega) hp.one_lt
    have h := next_prime_bound (a:=1) (b:=p^(e+1)) (by decide) hgt (by simpa using hi)
    have hp10 : p ≤ 10 := by
      simpa [Nat.pow_minFac (Nat.succ_ne_zero e), Nat.Prime.minFac_eq hp] using h
    have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      interval_cases p <;> norm_num at *
    rcases cases with rfl|rfl|rfl|rfl
    · exact exclude2 _ hi
    · exact exclude3 _ hi
    · exact exclude5 _ hi
    · exact exclude7 _ hi

/-- Digit lengths used after removing the full power of five from the reference scale. -/
private abbrev digitsLen (n : ℕ) := (Nat.digits 10 n).length

private lemma reflected_width {x B a H : ℕ} (hx : 0<x) (hB : 0<B)
    (bound : 10^H*x ≤ 2^a*B) : digitsLen (x*5^a)+H ≤ digitsLen B+a := by
  have hs : 10^H*(x*5^a) ≤ 10^a*B := by
    calc 10^H*(x*5^a) = (10^H*x)*5^a := by ring
         _ ≤ (2^a*B)*5^a := Nat.mul_le_mul_right _ bound
         _ = 10^a*B := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; ring
  have h := digit_gap (Nat.mul_pos hx (by positivity)) hs
  simpa [Nat.digits_base_pow_mul (by decide : 1<10) hB, digitsLen, Nat.add_comm] using h

private lemma reflected_total {B e : ℕ} (hB : 1<B) (hq : 100≤B.minFac)
    (hi : ∃ z : ℤ, S (B*5^e) = z) :
    25 ∣ ∑ j ∈ Finset.range (e+1),
       2^(e-j)*10^(digitsLen B+j-digitsLen (B*5^j)) := by
  let n := B*5^e
  let L := digitsLen n
  let b := digitsLen B
  let M := 5^(L-b+2)
  let w := fun d : ℕ => d*10^(L-digitsLen d)
  have hB0 : 0<B := by omega
  have hBn : B≤n := Nat.le_mul_of_pos_right _ (by positivity : 0<5^e)
  have hbL : b≤L := width_mono hBn
  have h100 : 100≤B := hq.trans (Nat.minFac_le (by omega))
  have hb2 : 2≤b := (Nat.lt_digits_length_iff (by decide : 1<10) B).mpr (by omega : 10^1≤B)
  have main : M ∣ ∑ d ∈ n.divisors, w d :=
    (pow_dvd_pow 5 (by omega : L-b+2≤L)).trans
      ((pow_dvd_pow_of_dvd (by decide : 5∣10) L).trans ((integral_iff n).mp hi))
  have rest : M ∣ ∑ d ∈ n.divisors with ¬ B ∣ d, w d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd,missing⟩ := Finset.mem_filter.mp hd
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd : d ∣ B*5^e)
    obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hy
    have hx0 := Nat.pos_of_dvd_of_pos hx hB0
    have hnot : ¬ B ∣ x := fun h => missing (h.trans (dvd_mul_right x _))
    have short := short_complement (dvd_refl B) hx hB0 hnot
    have hsmall := (Nat.le_div_iff_mul_le (Nat.minFac_pos B)).mp short
    have bound : 100*x≤2^a*B := by
      calc 100*x ≤ B.minFac*x := Nat.mul_le_mul_right _ hq
           _ = x*B.minFac := Nat.mul_comm _ _
           _ ≤ B := hsmall
           _ ≤ 2^a*B := Nat.le_mul_of_pos_left _ (by positivity)
    have wd := reflected_width (a:=a) (H:=2) hx0 hB0 bound
    have le : digitsLen (x*5^a) ≤ L := width_mono (Nat.le_of_dvd (Nat.mul_pos hB0 (pow_pos (by decide) e)) (Nat.dvd_of_mem_divisors hd))
    have hm : M ∣ 5^(a+(L-digitsLen (x*5^a))) := pow_dvd_pow 5 (by change digitsLen (x*5^a)+2≤b+a at wd; omega)
    rw [pow_add] at hm
    exact hm.trans (Nat.mul_dvd_mul (dvd_mul_left _ x) (pow_dvd_pow_of_dvd (by decide : 5∣10) _))
  have top : M ∣ ∑ d ∈ (B*5^e).divisors with B ∣ d, w d := by
    change M ∣ ∑ d ∈ n.divisors with B ∣ d, w d
    apply (Nat.dvd_add_iff_left rest).mpr
    simpa only [Finset.sum_filter_add_sum_filter_not] using main
  rw [multiple_divisors _ _ hB0, Finset.sum_image (by intro x hx y hy eq; exact Nat.eq_of_mul_eq_mul_left hB0 eq),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)] at top
  have scaled := Nat.mul_dvd_mul_left (2^e) top
  have top' : M ∣ (10^(L-b)*B)*(∑ j ∈ Finset.range (e+1),
      2^(e-j)*10^(b+j-digitsLen (B*5^j))) := by
    apply (dvd_mul_left M (2^e)).trans
    rw [show (10^(L-b)*B)*(∑ j ∈ Finset.range (e+1), 2^(e-j)*10^(b+j-digitsLen (B*5^j))) = 2^e*(∑ j ∈ Finset.range (e+1), w (B*5^j)) from ?_]
    · exact scaled
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j≤e := by simpa using Finset.mem_range.mp hj
    have wj := reflected_width (a:=j) (H:=0) hB0 hB0 (by simpa using (Nat.le_mul_of_pos_left B (by positivity : 0<2^j)))
    have wL : digitsLen (B*5^j)≤L := width_mono (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0<5) hj'))
    change digitsLen (B*5^j)+0≤b+j at wj
    change _ = 2^e*(B*5^j * 10^(L-digitsLen (B*5^j)))
    calc
      _ = B*2^(e-j)*(10^(L-b)*10^(b+j-digitsLen (B*5^j))) := by ring
      _ = B*2^(e-j)*(10^j*10^(L-digitsLen (B*5^j))) := by
          rw [←pow_add,←pow_add]; congr 2; omega
      _ = _ := by
          rw [show (10:ℕ)^j = 2^j*5^j by rw [←mul_pow]; norm_num,
            show (2:ℕ)^e = 2^(e-j)*2^j by rw [←pow_add,Nat.sub_add_cancel hj']]
          ring
  have hb5 : (5:ℕ).Coprime B := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by
    intro h; have := Nat.minFac_le_of_dvd (by decide : 2≤5) h; omega)
  change 5^(L-b+2) ∣ _ at top'
  rw [pow_add,show (10:ℕ)^(L-b) = 5^(L-b)*2^(L-b) by rw [←mul_pow]; norm_num,
    Nat.mul_assoc,Nat.mul_assoc] at top'
  have t := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<5) (L-b)) top'
  exact (((show (5:ℕ).Coprime 2 by decide).pow_right _).pow_left 2).dvd_of_dvd_mul_left t
    |> ((hb5.pow_left 2).dvd_of_dvd_mul_left)

private lemma reflected_finite (E : ℕ) (hE : E≤6) (B b : ℕ)
    (lo : 10^b≤B) (up : B<10^b*10) :
    ¬ 25 ∣ ∑ j ∈ Finset.range (E+1), 2^(E-j)*10^(b+1+j-digitsLen (B*5^j)) := by
  intro bad
  have c0 : 10^(b+1-digitsLen (B*1)) =
      (if B*1<10^b*10 then 1 else 1 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c1 : 10^(b+2-digitsLen (B*5)) =
      (if B*5<10^b*10 then 10 else 1 : ℕ) :=
    decimal_weight (h:=0) lo up (by decide) (by decide)
  have c2 : 10^(b+3-digitsLen (B*25)) =
      (if B*25<10^b*100 then 10 else 1 : ℕ) :=
    decimal_weight (h:=1) lo up (by decide) (by decide)
  have c3 : 10^(b+4-digitsLen (B*125)) =
      (if B*125<10^b*1000 then 10 else 1 : ℕ) :=
    decimal_weight (h:=2) lo up (by decide) (by decide)
  have c4 : 10^(b+5-digitsLen (B*625)) =
      (if B*625<10^b*1000 then 100 else 10 : ℕ) :=
    decimal_weight (h:=2) lo up (by decide) (by decide)
  have c5 : 10^(b+6-digitsLen (B*3125)) =
      (if B*3125<10^b*10000 then 100 else 10 : ℕ) :=
    decimal_weight (h:=3) lo up (by decide) (by decide)
  have c6 : 10^(b+7-digitsLen (B*15625)) =
      (if B*15625<10^b*100000 then 100 else 10 : ℕ) :=
    decimal_weight (h:=4) lo up (by decide) (by decide)

  simp only [mul_one] at c0
  interval_cases E <;> norm_num [Finset.sum_range_succ,Nat.add_assoc] at bad <;>
    simp only [c0,c1,c2,c3,c4,c5,c6] at bad <;>
    split_ifs at bad <;> norm_num at bad <;> omega

theorem second_five_reflected {B e : ℕ} (hB : 1<B) (hi : ∃ z : ℤ, S (5^e*B) = z) :
    B.minFac<100 := by
  by_contra! hq
  have hB0 : 0<B := by omega
  rw [Nat.mul_comm] at hi
  have bad := reflected_total hB hq hi
  obtain ⟨b,lo,up⟩ := digit_decade hB0
  have bl : digitsLen B=b+1 := by
    have ll := (Nat.lt_digits_length_iff (by decide : 1<10) B).mpr lo
    rw [←pow_succ] at up
    have uu := (Nat.digits_length_le_iff (by decide : 1<10) B).mpr up
    change (Nat.digits 10 B).length=b+1
    omega
  by_cases he : e≤6
  · exact reflected_finite e he B b lo up (bl ▸ bad)
  have ee : 7+(e-6)=e+1 := by omega
  rw [←ee,Finset.sum_range_add] at bad
  have tail : 25 ∣ ∑ j ∈ Finset.range (e-6),
      2^(e-(7+j))*10^(digitsLen B+(7+j)-digitsLen (B*5^(7+j))) := by
    apply Finset.dvd_sum
    intro j _
    have big : 10^2*B≤2^(7+j)*B :=
      Nat.mul_le_mul_right _ ((by decide : 10^2≤2^7).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    have wd := reflected_width (a:=7+j) (H:=2) hB0 hB0 big
    exact dvd_mul_of_dvd_right ((by decide : 25∣10^2).trans (pow_dvd_pow 10 (by omega))) _
  have front := (Nat.dvd_add_iff_left tail).mpr bad
  have scaled : 25 ∣ 2^(e-6)*∑ j ∈ Finset.range (6+1),
      2^(6-j)*10^(digitsLen B+j-digitsLen (B*5^j)) := by
    rw [Finset.mul_sum]
    have eq : ∀ j ∈ Finset.range 7, 2^(e-6)*(2^(6-j)*10^(digitsLen B+j-digitsLen (B*5^j))) =
        2^(e-j)*10^(digitsLen B+j-digitsLen (B*5^j)) := by
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [←Nat.mul_assoc,←pow_add]
      congr 2
      omega
    rw [Finset.sum_congr rfl eq]
    exact front
  have final := ((by decide : Nat.Coprime 25 2).pow_right (e-6)).dvd_of_dvd_mul_left scaled
  exact reflected_finite 6 le_rfl B b lo up (bl ▸ final)

/-- The two least distinct primes of any solution satisfy explicit absolute bounds. -/
theorem first_two_primes {n : ℕ} (hn : 0<n) (hi : ∃ z : ℤ, S n = z) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ p<q ∧ p=n.minFac ∧
      (∀ t : ℕ, t.Prime → t ∣ n → p<t → q≤t) ∧
      ((p=2 ∧ q<100) ∨ (p=3 ∧ (q=5 ∨ q=7)) ∨ (p=5 ∧ q<100)) := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact prime_power_nonintegral (by decide : Nat.Prime 2) 0 (by simpa using hi)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hsmall := next_prime_bound (a:=1) (b:=n) (by decide) (by omega) (by simpa using hi)
  have hp10 : p≤10 := by simpa [p] using hsmall
  obtain ⟨e,B,hnot,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hb0 : 0<B := by
    by_contra! h
    have h0 : B=0 := by omega
    simp_all
  have hb : 1<B := by
    by_contra! h
    have h1 : B=1 := by omega
    rw [h1,mul_one] at he
    exact prime_power_nonintegral hp e (he ▸ hi)
  let q := B.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqb : q ∣ B := Nat.minFac_dvd B
  have hqn : q ∣ n := he ▸ hqb.trans (dvd_mul_left B _)
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqn) (fun h => hnot (h ▸ hqb))
  have hi' : ∃ z : ℤ, S (p^e*B) = z := he ▸ hi
  refine ⟨p,q,hp,hq,Nat.minFac_dvd n,hqn,hpq,rfl,?_,?_⟩
  · intro t ht htn hpt
    rw [he] at htn
    rcases ht.dvd_mul.mp htn with htp|htb
    · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow htp)
      omega
    · exact Nat.minFac_le_of_dvd ht.two_le htb
  · have cs : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    rcases cs with h|h|h|h
    · rw [h] at hi'
      have hq' : q < 100 := second_prime_bound (by decide) hb (by decide) (by decide)
        (by decide) (by decide) (by decide) all_windows2 hi'
      exact Or.inl ⟨h,hq'⟩
    · rw [h] at hi'
      have hq' : q < 10 := second_prime_bound (by decide) hb (by decide) (by decide)
        (by decide) (by decide) (by decide) all_windows3 hi'
      right; left
      refine ⟨h,?_⟩
      have lo : 3<q := h ▸ hpq
      interval_cases q <;> norm_num at *
    · rw [h] at hi'
      have hq' : q < 100 := second_five_reflected hb hi'
      exact Or.inr (Or.inr ⟨h,hq'⟩)
    · rw [h] at hi'
      have hq' : q < 10 := second_prime_bound (by decide) hb (by decide) (by decide)
        (by decide) (by decide) (by decide) all_windows7 hi'
      have lo : 7<q := h ▸ hpq
      interval_cases q <;> norm_num at *

end OMA.DecimalDivisors

namespace OMA.R_oeis_a276465_R2
open OMA.S_oeis_a276465 OMA.DecimalDivisors

/-- The remaining divisor-count bound is needed only for the three surviving prime patterns. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ n.minFac < q ∧
      ((n.minFac=2 ∧ q<100) ∨ (n.minFac=3 ∧ (q=5 ∨ q=7)) ∨ (n.minFac=5 ∧ q<100))) →
    (∃ z : ℤ, S n = z) → n.divisors.card ≤ 48

/-- A finite classification, with a prime bound for pruning the search tree. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n.divisors.card ≤ 48 →
    n ≤ (fun t : ℕ => 10*t^3)^[48] 1 →
    (∀ a b : ℕ, n = a*b → 0 < a → 1 < b → b.minFac ≤ 10*a*a.divisors.card) →
    10^(Nat.digits 10 n).length ∣
      ∑ d ∈ n.divisors, d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length) →
    n = 16450

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276465.main := by
  intro h₁ h₂ n hn
  constructor
  · intro hi
    obtain ⟨p,q,_,hq,_,hd,hpq,rfl,_,hcases⟩ := first_two_primes hn hi
    have ht := h₁ n hn ⟨q,hq,hd,hpq,hcases⟩ hi
    apply h₂ n hn ht
    · have h := bounded_completion 48 (a:=1) (b:=n) (by decide) hn (by simpa using hi)
          (by simpa using (show n.divisors.card ≤ 1+48 by omega))
      simpa only [one_mul] using h
    · rintro a b rfl ha hb
      exact next_prime_bound ha hb hi
    · exact (integral_iff n).mp hi
  · rintro rfl
    apply (integral_iff 16450).mpr
    exact ⟨9, by decide +kernel⟩

end OMA.R_oeis_a276465_R2
