import OMAStatements.S_oeis_a220848

/-! On indices of nondecreasing divisor count the sequence is strictly increasing.
A prime index also cannot collide with any smaller index. The remaining
cases are descents from at least six divisors, with a composite larger
index whose squared divisor product lies strictly between the same
power of the smaller index and of its successor. We split on whether
the larger index is a nonsquare or a square. -/
namespace OMA.R_oeis_a220848_R1
open Finset OMA.S_oeis_a220848

private lemma product_square (n : ℕ) :
    (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card := by
  have swap : (∏ d ∈ n.divisors, d) = ∏ d ∈ n.divisors, n / d := by
    simpa using (Nat.prod_divisorsAntidiagonal (n := n) (fun x _ => x)).symm.trans
      (Nat.prod_divisorsAntidiagonal' (n := n) (fun x _ => x))
  rw [pow_two]
  conv_lhs => rhs; rw [swap]
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ n.divisors, n := prod_congr rfl fun d hd =>
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp

/-- Apart from the last prefix, each prefix product is at most half the full product. -/
private lemma prefix_bound (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    2 * (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) ≤ (s.card + 1) * (∏ e ∈ s, e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let z := s.max' hs
  have hz : z ∈ s := s.max'_mem hs
  let f := fun d : ℕ => ∏ e ∈ s.filter (· ≤ d), e
  let B := ∏ e ∈ s, e
  have last : f z = B := by
    dsimp [f, B]
    rw [filter_eq_self.mpr (fun i hi => s.le_max' i hi)]
  have cap (d : ℕ) (hd : d ∈ s.erase z) : 2 * f d ≤ B := by
    obtain ⟨hne, hds⟩ := mem_erase.mp hd
    have hlt := lt_of_le_of_ne (s.le_max' d hds) hne
    have hz2 : 2 ≤ z := by have := hpos d hds; omega
    have sub : s.filter (· ≤ d) ⊆ s.erase z := by
      intro x hx
      obtain ⟨hxs, hxd⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by omega, hxs⟩
    have hp := prod_dvd_prod_of_subset _ _ id sub
    have hB : 0 < ∏ e ∈ s.erase z, e := prod_pos fun e he => hpos e (mem_of_mem_erase he)
    have hle : f d ≤ ∏ e ∈ s.erase z, e := Nat.le_of_dvd hB hp
    exact (Nat.mul_le_mul hz2 hle).trans_eq (mul_prod_erase s id hz)
  change 2 * (∑ d ∈ s, f d) ≤ (s.card + 1) * B
  rw [← add_sum_erase s f hz, last, Nat.mul_add, Finset.mul_sum]
  have hc := sum_le_sum cap
  have hc' : (∑ d ∈ s.erase z, 2 * f d) ≤ (s.erase z).card * B := by simpa using hc
  have hcard := card_erase_add_one hz
  rw [← hcard]
  nlinarith only [hc']

private lemma split_last (n : ℕ) (hn : 0 < n) :
    a n = (∏ d ∈ n.divisors, d) +
      ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
  have htop := Nat.mem_divisors_self n hn.ne'
  unfold a
  rw [← add_sum_erase _ _ htop]
  congr 1
  · rw [filter_eq_self.mpr (fun d hd => Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))]
  · apply sum_congr rfl
    intro d hd
    have h := mem_erase.mp hd
    have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h.2)) h.1
    congr 1
    ext e
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨he, hed⟩
      exact ⟨⟨by omega, he⟩, hed⟩
    · tauto

private lemma power_bound (n t : ℕ) (ht : 2 ≤ t) :
    (2*n+t)^2 * n^t ≤ 4*n^2*(n+1)^t := by
  induction t, ht using Nat.le_induction with
  | base => ring_nf; omega
  | succ t ht ih =>
    have step : n*(2*n+(t+1))^2 ≤ (n+1)*(2*n+t)^2 := by
      nlinarith [Nat.mul_le_mul_left n ht, Nat.zero_le (t*t)]
    calc
      _ = (n*(2*n+(t+1))^2)*n^t := by ring
      _ ≤ ((n+1)*(2*n+t)^2)*n^t := Nat.mul_le_mul_right _ step
      _ = (n+1)*((2*n+t)^2*n^t) := by ring
      _ ≤ (n+1)*(4*n^2*(n+1)^t) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private lemma lower (n : ℕ) (hn : 1 < n) : n^n.divisors.card < (a n)^2 := by
  rw [← product_square, split_last n (by omega)]
  have hone : 1 ∈ n.divisors.erase n := by simp [hn.ne, show n ≠ 0 by omega]
  have hpos : 0 < ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨1, hone, prod_pos fun e he =>
      Nat.pos_of_mem_divisors (mem_of_mem_erase (mem_filter.mp he).1)⟩
  exact Nat.pow_lt_pow_left (by omega) (by decide)

private lemma upper (n : ℕ) (hn : 0 < n) : (a n)^2 ≤ (n+1)^n.divisors.card := by
  by_cases h1 : n = 1
  · subst n; decide +kernel
  let s := n.divisors.erase n
  let B := ∏ e ∈ s, e
  let D := ∏ e ∈ n.divisors, e
  let t := n.divisors.card
  let S := ∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e
  have htop := Nat.mem_divisors_self n hn.ne'
  have hcard : s.card + 1 = t := card_erase_add_one htop
  have hs : 1 ∈ s := by simp [s, hn.ne', Ne.symm h1]
  have ht : 2 ≤ t := by have := card_pos.mpr ⟨1, hs⟩; omega
  have hD : n*B = D := mul_prod_erase _ id htop
  have ha : a n = D + S := split_last n hn
  have hcap : 2*S ≤ t*B := by
    rw [← hcard]
    exact prefix_bound s (fun _ h => Nat.pos_of_mem_divisors (mem_of_mem_erase h))
  have hb : 2*n*a n ≤ (2*n+t)*D := by
    rw [ha, ← hD]
    nlinarith only [Nat.mul_le_mul_left n hcap]
  have hp := Nat.pow_le_pow_left hb 2
  have ps : D^2 = n^t := product_square n
  rw [Nat.mul_pow, Nat.mul_pow (2*n+t), ps] at hp
  have res := hp.trans (power_bound n t ht)
  rw [show (2*n)^2 = 4*n^2 by ring] at res
  exact Nat.le_of_mul_le_mul_left res (by positivity)

private lemma increasing (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (hc : m.divisors.card ≤ n.divisors.card) : a m < a n := by
  have step := calc
    (a m)^2 ≤ (m+1)^m.divisors.card := upper m hm
    _ ≤ n^m.divisors.card := Nat.pow_le_pow_left hmn _
    _ ≤ n^n.divisors.card := Nat.pow_le_pow_right (by omega) hc
    _ < (a n)^2 := lower n (by omega)
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.pow_le_pow_left h 2)) step)

private lemma prime_value {p : ℕ} (hp : p.Prime) : a p = 1 + p := by
  simp [a, hp.divisors, hp.one_lt.not_ge, hp.ne_one.symm, hp.one_lt.le,
    Finset.filter_insert, Finset.filter_singleton]

/-- The least prime factor of m divides every noninitial prefix product. -/
private lemma avoids_larger_prime {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hn : n.Prime) : a m ≠ a n := by
  by_cases h1 : m = 1
  · subst m
    rw [prime_value hn, show a 1 = 1 by decide +kernel]
    omega
  let f := fun d : ℕ => ∏ e ∈ m.divisors.filter (· ≤ d), e
  have one : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have f1 : f 1 = 1 := by
    apply prod_eq_one
    intro x hx
    obtain ⟨hx, hle⟩ := mem_filter.mp hx
    have := Nat.pos_of_mem_divisors hx
    omega
  have hdvd : m.minFac ∣ ∑ d ∈ m.divisors.erase 1, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd1, hdm⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hdm
    apply Finset.dvd_prod_of_mem id
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m, hm.ne'⟩,
      Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdm)⟩
  intro h
  change ∑ d ∈ m.divisors, f d = a n at h
  rw [← add_sum_erase _ _ one, f1, prime_value hn] at h
  rw [Nat.add_left_cancel h] at hdvd
  have he := hn.eq_one_or_self_of_dvd _ hdvd
  have hlo := (Nat.minFac_prime h1).two_le
  have hhi := Nat.minFac_le (n := m) hm
  omega

/-- Remove the largest divisor from an arbitrary finite list of factors. -/
private lemma peel {s : Finset ℕ} {z : ℕ} (hz : z ∈ s) (hm : ∀ x ∈ s, x ≤ z) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) = (∏ e ∈ s, e) +
      ∑ d ∈ s.erase z, ∏ e ∈ (s.erase z).filter (· ≤ d), e := by
  rw [← add_sum_erase _ _ hz, filter_eq_self.mpr hm]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdz, hds⟩ := mem_erase.mp hd
  have hlt := lt_of_le_of_ne (hm d hds) hdz
  congr 1
  ext e
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hes, hed⟩
    exact ⟨⟨by omega, hes⟩, hed⟩
  · tauto

private lemma geometric_tail (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) < 2 * (∏ e ∈ s, e) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert z s hz ih =>
    have hnot : z ∉ s := fun h => (hz z h).false
    have hmax : ∀ d ∈ insert z s, d ≤ z := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (hz _ hd).le
    rw [peel (mem_insert_self _ _) hmax, erase_insert hnot, prod_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; have := hs z (mem_insert_self _ _); omega
    · obtain ⟨x, hx⟩ := hne
      have hz2 : 2 ≤ z := by have := hs x (mem_insert_of_mem hx); have := hz x hx; omega
      have h := ih (fun x hx => hs x (mem_insert_of_mem hx))
      have := Nat.mul_le_mul_right (∏ e ∈ s, e) hz2
      omega

/-- After the two largest prefix products, the residual is less than twice
the third largest. The largest proper divisor z satisfies n ≤ z². -/
private lemma composite_tail {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    ∃ B z E : ℕ, 0 < B ∧ 2 ≤ z ∧ n ≤ z^2 ∧
      (∏ d ∈ n.divisors, d) = n*B ∧ a n = n*B+B+E ∧ E*z < 2*B := by
  let s := n.divisors.erase n
  have hone : 1 ∈ s := by simp [s, hn.ne, show n ≠ 0 by omega]
  let z := s.max' ⟨1, hone⟩
  have hz : z ∈ s := s.max'_mem _
  have hm (d : ℕ) (hd : d ∈ s) : d ≤ z := s.le_max' d hd
  have hp := Nat.minFac_prime hn.ne'
  have hpm : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (by
    intro eq; exact hc (eq ▸ hp))
  have hz2 : 2 ≤ z := hp.two_le.trans (hm _ (mem_erase.mpr ⟨hpm.ne,
    Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩⟩))
  have hdiv := Nat.dvd_of_mem_divisors (mem_of_mem_erase hz)
  have comp := Nat.div_mul_cancel hdiv
  have hzbound : n / z ≤ z := hm _ (mem_erase.mpr ⟨(Nat.div_lt_self (by omega) hz2).ne,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv, by omega⟩⟩)
  let B := ∏ d ∈ s, d
  let C := ∏ d ∈ s.erase z, d
  let E := ∑ d ∈ s.erase z, ∏ e ∈ (s.erase z).filter (· ≤ d), e
  have hB : z*C = B := mul_prod_erase s id hz
  have hD : n*B = ∏ d ∈ n.divisors, d := mul_prod_erase _ id (Nat.mem_divisors_self n (by omega))
  have hE : E < 2*C := geometric_tail _ (fun _ h => Nat.pos_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase h)))
  refine ⟨B, z, E, prod_pos (fun _ h => Nat.pos_of_mem_divisors (mem_of_mem_erase h)), hz2,
    ?_, hD.symm, ?_, ?_⟩
  · simpa [comp, pow_two] using Nat.mul_le_mul_right z hzbound
  · rw [split_last n (by omega), ← hD]
    change n * B + (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) = _
    rw [peel hz hm]
    dsimp only [B, E]
    omega
  · nlinarith only [Nat.mul_lt_mul_of_pos_right hE (by omega : 0 < z), hB]

private lemma divisor_count_bound {m : ℕ} (hm : 0 < m) :
    m.divisors.card ≤ 2 * m.sqrt := by
  let I := Finset.Icc 1 m.sqrt
  have sub : m.divisors ⊆ I ∪ I.image (m / ·) := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hprod := Nat.div_mul_cancel hdvd
    by_cases h : d ≤ m.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdpos, h⟩)
    · apply mem_union_right _ ∘ mem_image.mpr
      refine ⟨m/d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos, ?_⟩, ?_⟩
      · by_contra! hq
        have := Nat.mul_le_mul (show m.sqrt+1 ≤ m/d by omega) (show m.sqrt+1 ≤ d by omega)
        have hroot := Nat.lt_succ_sqrt m
        simp only [Nat.succ_eq_add_one] at hroot
        omega
      · exact Nat.div_div_self hdvd hm.ne'
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [I]; omega


/-- Even before inspecting the leading divisor products, a collision must cross
a logarithmic gap scaled by the change in the number of divisors. -/
private lemma collision_gap {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n) :
    (m : ℝ) * Real.log m * ((m.divisors.card : ℝ) - n.divisors.card) <
      (n.divisors.card : ℝ) * (n + 1 - (m : ℝ)) := by
  have hm1 : 1 < m := by
    by_contra! h
    have hmone : m = 1 := by omega
    subst m
    have : 1 ≤ n.divisors.card := card_pos.mpr ⟨n, Nat.mem_divisors_self n (by omega)⟩
    have hc : (Nat.divisors 1).card ≤ n.divisors.card := by simpa using this
    exact (increasing 1 n (by decide) hlt hc).ne he
  have hn : m^m.divisors.card < (n+1)^n.divisors.card :=
    (lower m hm1).trans_le (he ▸ upper n (by omega))
  have hR : (m : ℝ)^m.divisors.card < ((n : ℝ)+1)^n.divisors.card := by exact_mod_cast hn
  have hlog := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/(m:ℝ) by positivity)
  rw [Real.log_div (by positivity) hmpos.ne'] at h
  have hh : (m:ℝ)*(Real.log (n+1) - Real.log m) ≤ n+1-(m:ℝ) := by
    calc
      _ ≤ (m:ℝ)*(((n:ℝ)+1)/m-1) := mul_le_mul_of_nonneg_left h hmpos.le
      _ = _ := by field_simp
  nlinarith only [mul_lt_mul_of_pos_left hlog hmpos,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n.divisors.card : (0:ℝ) ≤ _)]

set_option maxRecDepth 8000 in
private lemma small_injective : Set.InjOn a (↑(range 256) : Set ℕ) := by
  apply card_image_iff.mp
  change ((range 256).image a).card = 256
  decide +kernel

/-- For the largest proper divisor z of the larger composite, a putative
collision must satisfy (n-m) z ≥ 2m. -/
private lemma separated {m n z : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n)
    (hc : n.divisors.card < m.divisors.card) (hz : 2 ≤ z) (hzn : n ≤ z^2) :
    2*m ≤ (n-m)*z := by
  by_contra! close
  by_cases small : m < 128
  · have := Nat.mul_le_mul_left (n-m) hz
    have eq := small_injective (x₁ := m) (x₂ := n) (by simpa using (show m < 256 by omega))
      (by simpa using (show n < 256 by omega)) he
    omega
  have h128 : 128 ≤ m := by omega
  have logs : (9/2:ℝ) < Real.log m := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2^7)
      (show (2:ℝ)^7 ≤ m by norm_num; exact_mod_cast h128)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hdelta : (1:ℝ) ≤ (m.divisors.card:ℝ)-n.divisors.card := by
    have h : (n.divisors.card:ℝ)+1 ≤ m.divisors.card := by exact_mod_cast hc
    linarith
  have hg := collision_gap hm hlt he
  have hgap : 9*m < 2*(n.divisors.card*(n-m+1)) := by
    have hsub : ((n-m:ℕ):ℝ) = (n:ℝ)-m := Nat.cast_sub hlt.le
    have h : (9:ℝ)*m < 2*((n.divisors.card:ℝ)*(((n-m:ℕ):ℝ)+1)) := by
      rw [hsub]
      nlinarith only [hg, mul_lt_mul_of_pos_left logs hmpos,
        mul_le_mul_of_nonneg_left hdelta (show 0 ≤ (m:ℝ)*Real.log m from
          mul_nonneg hmpos.le (by linarith))]
    exact_mod_cast h
  have ht := divisor_count_bound hm
  have hs := Nat.sqrt_le m
  have hs4 : 4 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsz : m.sqrt ≤ z := by
    by_contra! h
    have h' := Nat.mul_self_lt_mul_self h
    nlinarith only [hs, hzn, h', hlt]
  have htn : n.divisors.card ≤ 2*z := by omega
  have half : 2*n.divisors.card ≤ m := by
    have h := Nat.mul_le_mul_left m.sqrt hs4
    omega
  have h := Nat.mul_le_mul_right (n-m) htn
  nlinarith only [hgap, h, close, half]

/-- Once the smaller index has more divisors, a collision would still require
its full divisor product to be strictly *smaller* than the other's. -/
private lemma product_order {m n : ℕ} (hm : 0 < m) (hlt : m < n) (he : a m = a n)
    (hc : n.divisors.card < m.divisors.card) (hnp : ¬ n.Prime) :
    m^m.divisors.card < n^n.divisors.card := by
  obtain ⟨B,z,E,hB,hz,hzn,hD,ha,hE⟩ := composite_tail (show 1 < n by omega) hnp
  have far := separated hm hlt he hc hz hzn
  have htail : m*E < (n-m)*B := by
    suffices h : (m*E)*z < ((n-m)*B)*z from Nat.lt_of_mul_lt_mul_right h
    nlinarith only [Nat.mul_lt_mul_of_pos_left hE hm, Nat.mul_le_mul_right B far]
  let D := ∏ d ∈ m.divisors, d
  have hge : (m+1)*D ≤ m*a m := by
    have hm1 : 1 < m := by
      by_contra! h
      have e : m = 1 := by omega
      subst m
      simp at hc
      have hpos := card_pos.mpr ⟨n, Nat.mem_divisors_self n (by omega)⟩
      omega
    let s := m.divisors.erase m
    have hone : 1 ∈ s := by simp [s, hm1.ne, hm.ne']
    let z' := s.max' ⟨1, hone⟩
    have split := peel (s.max'_mem ⟨1, hone⟩) (fun x hx => s.le_max' x hx)
    have prod : m*(∏ e ∈ s, e) = D := mul_prod_erase _ id (Nat.mem_divisors_self m hm.ne')
    have ha' := split_last m hm
    change a m = D + (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) at ha'
    rw [split] at ha'
    have hsum : D + (∏ e ∈ s, e) ≤ a m := by omega
    nlinarith only [Nat.mul_le_mul_left m hsum, prod]
  rw [he, ha] at hge
  have hmn : n-m+m=n := Nat.sub_add_cancel hlt.le
  have hsmall : (m+1)*D < (m+1)*(n*B) := by
    nlinarith only [hge, htail, congrArg (· * B) hmn]
  have : D < n*B := Nat.lt_of_mul_lt_mul_left hsmall
  rw [← product_square, ← product_square, hD]
  exact Nat.pow_lt_pow_left this (by decide)

private lemma value_three {n p : ℕ} (hp : 1 < p) (hn : p < n)
    (hs : n.divisors = {1,p,n}) : a n = 1+p+p*n := by
  have h01 : (1 : ℕ) ∉ ({p} : Finset ℕ) := by simp only [mem_singleton]; omega
  have h02 : (1 : ℕ) ∉ ({p,n} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h12 : (p : ℕ) ∉ ({n} : Finset ℕ) := by simp only [mem_singleton]; omega
  simp (disch := omega) [a, hs, prod_insert h01, sum_insert h02, prod_insert h02, sum_insert h12, prod_insert h12, Finset.filter_insert, Finset.filter_singleton,
    show (1 : ℕ) ≤ p by omega, show ¬(p : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ n by omega, show ¬(n : ℕ) ≤ 1 by omega, show (p : ℕ) ≤ n by omega, show ¬(n : ℕ) ≤ p by omega]
  ring

private lemma value_four {m q : ℕ} (hq : 2 < q) (hm : q < m) (he : 2*q=m)
    (hs : m.divisors = {1,2,q,m}) : a m = 3+m+m^2 := by
  have h01 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by simp only [mem_singleton]; omega
  have h02 : (1 : ℕ) ∉ ({2,q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h03 : (1 : ℕ) ∉ ({2,q,m} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h12 : (2 : ℕ) ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; omega
  have h13 : (2 : ℕ) ∉ ({q,m} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h23 : (q : ℕ) ∉ ({m} : Finset ℕ) := by simp only [mem_singleton]; omega
  simp (disch := omega) [a, hs, prod_insert h01, prod_insert h02, sum_insert h03, prod_insert h03, prod_insert h12, sum_insert h13, prod_insert h13, sum_insert h23, prod_insert h23, Finset.filter_insert, Finset.filter_singleton,
    show (1 : ℕ) ≤ q by omega, show ¬(q : ℕ) ≤ 1 by omega, show (2 : ℕ) ≤ q by omega, show ¬(q : ℕ) ≤ 2 by omega, show (1 : ℕ) ≤ m by omega, show ¬(m : ℕ) ≤ 1 by omega, show (2 : ℕ) ≤ m by omega, show ¬(m : ℕ) ≤ 2 by omega, show (q : ℕ) ≤ m by omega, show ¬(m : ℕ) ≤ q by omega]
  nlinarith [congrArg (· * m) he]

private lemma odd_index_even_value {m : ℕ} (hodd : Odd m) (hc : Even m.divisors.card) :
    Even (a m) := by
  unfold a
  rw [Finset.even_sum_iff_even_card_odd, Finset.filter_eq_self.mpr]
  · exact hc
  · intro d hd
    apply Finset.prod_induction _ (fun t : ℕ => Odd t)
    · exact fun _ _ => Odd.mul
    · exact odd_one
    · intro e he
      obtain ⟨v,hv⟩ := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
      rw [hv, Nat.odd_mul] at hodd
      exact hodd.1

private lemma three_case {n : ℕ} (large : 256 ≤ n) (hnp : ¬ n.Prime)
    (hc : n.divisors.card ≤ 3) : n.divisors.card = 3 ∧ a n % 4 = 3 := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp1 := hp.one_lt
  have hpn : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hp))
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hqd : q ∣ n := Nat.div_dvd_of_dvd hpd
  have hprod : q*p=n := Nat.div_mul_cancel hpd
  have hq1 : 1 < q := by by_contra! h; have := Nat.mul_le_mul_right p h; omega
  have hqn : q < n := Nat.div_lt_self (by omega) hp1
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq1 hqd
  have hsub : ({1,p,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Nat.mem_divisors.mpr ⟨by first | exact hpd | simp, by omega⟩
  have card3 : ({1,p,n} : Finset ℕ).card = 3 := by

    have h02 : (1 : ℕ) ∉ ({p,n} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
    have h12 : (p : ℕ) ∉ ({n} : Finset ℕ) := by simp only [mem_singleton]; omega
    simp [card_insert_of_notMem h02, card_insert_of_notMem h12]
  have set3 := (eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard := card_le_card hsub
  have qeq : q = p := by
    have h := Nat.mem_divisors.mpr (show q ∣ n ∧ n ≠ 0 from ⟨hqd,by omega⟩)
    rw [set3] at h
    simp only [mem_insert, mem_singleton] at h
    omega
  have po : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · rw [qeq,h] at hprod
      omega
    · exact h
  have hn3 : a n % 4 = 3 := by
    rw [value_three hp1 hpn set3, ← hprod, qeq]
    obtain ⟨k,hk⟩ := po
    rw [hk, show 1+(2*k+1)+(2*k+1)*((2*k+1)*(2*k+1)) = 4*(2*k^3+3*k^2+2*k)+3 by ring]
    omega
  exact ⟨by omega,hn3⟩

private lemma even_four_case {m : ℕ} (hm8 : 8 < m) (hmEven : Even m)
    (cm : m.divisors.card = 4) : a m = 3+m+m^2 ∧ a m % 4 = 1 := by
  have hm : 0 < m := by omega
  let u := m/2
  have hu : 2*u=m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hmEven)
  have hu1 : 2 < u := by omega
  have hum : u < m := by omega
  have sub : ({1,2,u,m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [hm.ne']
    · exact Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp hmEven,hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨2, by omega⟩,hm.ne'⟩
    · exact Nat.mem_divisors_self _ hm.ne'
  have card4 : ({1,2,u,m} : Finset ℕ).card = 4 := by

    have h03 : (1 : ℕ) ∉ ({2,u,m} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega

    have h13 : (2 : ℕ) ∉ ({u,m} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
    have h23 : (u : ℕ) ∉ ({m} : Finset ℕ) := by simp only [mem_singleton]; omega
    simp [card_insert_of_notMem h03, card_insert_of_notMem h13, card_insert_of_notMem h23]
  have set4 := (eq_of_subset_of_card_le sub (by omega)).symm
  have hmod : m % 4 = 2 := by
    by_contra! bad
    have hd : 4 ∣ m := by omega
    have h := Nat.mem_divisors.mpr (show 4 ∣ m ∧ m ≠ 0 from ⟨hd,hm.ne'⟩)
    rw [set4] at h
    simp only [mem_insert, mem_singleton] at h
    omega
  have hk : m = 4*(m/4)+2 := by omega
  have hval := value_four hu1 hum hu set4
  have hh : a m % 4 = 1 := by
    rw [hval]
    generalize m/4 = k at hk
    rw [hk, show 3+(4*k+2)+(4*k+2)^2 = 4*(4*k^2+5*k+2)+1 by ring]
    omega
  exact ⟨hval,hh⟩

private lemma four_three {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hnp : ¬ n.Prime) (hc : n.divisors.card < m.divisors.card)
    (hc4 : m.divisors.card ≤ 4) : a m ≠ a n := by
  intro same
  by_cases small : n < 256
  · have := small_injective (x₁ := m) (x₂ := n) (by simpa using (show m < 256 by omega))
      (by simpa using small) same
    omega
  have hm8 : 8 < m := by
    by_contra! h
    have low : a m ≤ 75 := by interval_cases m <;> decide +kernel
    obtain ⟨B,z,E,hB,_,_,_,ha,_⟩ := composite_tail (show 1 < n by omega) hnp
    have := Nat.mul_le_mul_left n (show 1 ≤ B by omega)
    rw [same,ha] at low
    omega
  obtain ⟨cn,hn3⟩ := three_case (show 256 ≤ n by omega) hnp (by omega)
  have cm : m.divisors.card = 4 := by omega
  rcases Nat.even_or_odd m with hmEven | hmOdd
  · have hh := (even_four_case hm8 hmEven cm).2
    omega
  · have hv := odd_index_even_value hmOdd (by rw [cm]; decide)
    obtain ⟨k,hk⟩ := hv
    omega

private lemma five_shape {m : ℕ} (hm : 1 < m) (hc : m.divisors.card=5) :
    ∃ p : ℕ, p.Prime ∧ m = p^4 := by
  let p := m.minFac
  let e := m.factorization p
  let b := ordCompl[p] m
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
  have hb : 0 < b := Nat.ordCompl_pos p (by omega)
  have prod : p^e*b=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have cp : (p^e).Coprime b := (Nat.coprime_ordCompl hp (by omega : m ≠ 0)).pow_left e
  have h := cp.card_divisors_mul
  rw [prod,hc,Nat.divisors_prime_pow hp] at h
  simp only [card_map,card_range] at h
  have hd : e+1 ∣ 5 := ⟨_,h⟩
  have eq := (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ hd
  have he4 : e=4 := by omega
  have bc : b.divisors.card=1 := by rw [he4] at h; omega
  have one : 1 ∈ b.divisors := by simp [hb.ne']
  obtain ⟨x,hx⟩ := card_eq_one.mp bc
  have self := Nat.mem_divisors_self b hb.ne'
  rw [hx,mem_singleton] at self one
  refine ⟨p,hp,?_⟩
  simpa [he4, show b=1 by omega] using prod.symm

private lemma five_value {p : ℕ} (hp : p.Prime) :
    a (p^4) = 1+p+p^3+p^6+p^10 := by
  unfold a
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, Finset.filter_map, Function.comp_def, Finset.prod_map]
  change (∑ i ∈ range 5, ∏ k ∈ (range 5).filter (fun k => p^k ≤ p^i), p^k) = _
  simp_rw [Nat.pow_le_pow_iff_right hp.one_lt]
  have filt (i : ℕ) (hi : i < 5) : (range 5).filter (· ≤ i) = range (i+1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_congr rfl (fun i hi => congrArg (fun s : Finset ℕ => ∏ k ∈ s, p^k) (filt i (mem_range.mp hi)))]
  norm_num [sum_range_succ,prod_range_succ]
  <;> ring

/-- An odd prime fourth power cannot collide with an even four-divisor index.
The two neighbouring arguments are p^5+(p-1)/2 and its successor. -/
private lemma fourth_power_squeeze {p n : ℕ} (hp : p.Prime) (ho : Odd p) :
    a (p^4) ≠ 3+n+n^2 := by
  obtain ⟨k,hk⟩ := ho
  have hkpos : 0 < k := by have := hp.one_lt; omega
  let x := p^5+k
  have lower' : 3+x+x^2 < a (p^4) := by
    rw [five_value hp]
    dsimp [x]
    rw [hk]
    ring_nf
    omega
  have upper' : a (p^4) < 3+(x+1)+(x+1)^2 := by
    rw [five_value hp]
    dsimp [x]
    rw [hk]
    ring_nf
    omega
  intro he
  rcases le_or_gt n x with h | h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show x+1 ≤ n by omega) 2
    omega

private lemma five_case {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hnp : ¬ n.Prime)
    (hc : n.divisors.card < m.divisors.card) (cm : m.divisors.card=5) : a m ≠ a n := by
  intro he
  by_cases small : n < 256
  · have := small_injective (x₁ := m) (x₂ := n) (by simpa using (show m < 256 by omega))
      (by simpa using small) he
    omega
  have hm1 : 1 < m := by
    by_contra! h
    have e : m=1 := by omega
    simp [e] at cm
  obtain ⟨p,hp,rfl⟩ := five_shape hm1 cm
  have cn : 3 ≤ n.divisors.card := by
    by_contra! h
    have := (three_case (show 256 ≤ n by omega) hnp (by omega)).1
    omega
  rcases hp.eq_two_or_odd' with rfl | odd
  · have av : a (2^4) = 1099 := by decide +kernel
    have h := lower n (show 1 < n by omega)
    have hh := Nat.pow_le_pow_right (show 0 < n by omega) cn
    have h256 := Nat.pow_le_pow_left (show 256 ≤ n by omega) 3
    rw [← he,av] at h
    omega
  have res : a (p^4) % 4 = 1 := by
    obtain ⟨k,hk⟩ := odd
    rw [five_value hp, hk]
    ring_nf
    omega
  by_cases cn3 : n.divisors.card ≤ 3
  · have := (three_case (show 256 ≤ n by omega) hnp cn3).2
    omega
  have cn4 : n.divisors.card = 4 := by omega
  rcases Nat.even_or_odd n with neven | nodd
  · exact fourth_power_squeeze hp odd (he.trans (even_four_case (by omega) neven cn4).1)
  · obtain ⟨k,hk⟩ := odd_index_even_value nodd (by rw [cn4]; decide)
    omega

def H1 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ n.Prime → n.divisors.card < m.divisors.card →
  6 ≤ m.divisors.card → m^m.divisors.card < n^n.divisors.card →
  n^n.divisors.card < (m+1)^m.divisors.card → Even n.divisors.card → a m ≠ a n

def H2 : Prop := ∀ m n : ℕ, 0 < m → m < n → ¬ n.Prime → n.divisors.card < m.divisors.card →
  6 ≤ m.divisors.card → m^m.divisors.card < n^n.divisors.card →
  n^n.divisors.card < (m+1)^m.divisors.card → Odd n.divisors.card → a m ≠ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220848.main := by
  intro evenCase oddCase
  have sep (m n : ℕ) (hm : 0 < m) (hmn : m < n) : a m ≠ a n := by
    by_cases hp : n.Prime
    · exact avoids_larger_prime hm hmn hp
    rcases le_or_gt m.divisors.card n.divisors.card with hc | hc
    · exact (increasing m n hm hmn hc).ne
    · intro he
      have cm : 6 ≤ m.divisors.card := by
        by_contra! h
        by_cases h4 : m.divisors.card ≤ 4
        · exact four_three hm hmn hp hc h4 he
        · exact five_case hm hmn hp hc (by omega) he
      have lo := product_order hm hmn he hc hp
      have hi := lower n (show 1 < n by omega)
      rw [← he] at hi
      have upper' := hi.trans_le (upper m hm)
      rcases Nat.even_or_odd n.divisors.card with h | h
      · exact evenCase m n hm hmn hp hc cm lo upper' h he
      · exact oddCase m n hm hmn hp hc cm lo upper' h he
  intro m n hm hn he
  rcases lt_trichotomy m n with h | h | h
  · exact (sep m n hm h he).elim
  · exact h
  · exact (sep n m hn h he.symm).elim

end OMA.R_oeis_a220848_R1
