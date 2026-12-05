import OMAReductions.R_oeis_a065657_R1

/-!
# Small prime supports in the golden-ratio totient problem

Credit @parton69 (Codex, gpt-6), Joseph L. Pe, Sudharsan Rajendiran,
and @wesleyfei1 for the support-based comparison in desk note #908048.
-/

namespace OMA.R_oeis_a065657_R1_H2_R1

open OMA.S_oeis_a065657

private def factor (p : ℕ) : ℚ := p / ((p : ℚ)-1)

private def weight (l : List ℕ) : ℚ := (l.map factor).prod

private theorem factor_one_le {p : ℕ} (hp : 2 ≤ p) : 1 ≤ factor p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  apply (le_div_iff₀ (by linarith : 0 < (p : ℚ)-1)).mpr
  linarith

private theorem factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : factor q ≤ factor p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factor
  apply (div_le_div_iff₀ (by linarith : 0 < (q : ℚ)-1) (by linarith : 0 < (p : ℚ)-1)).mpr
  linarith only [hpq']

private theorem weight_ge_one {l : List ℕ} (h : ∀ p ∈ l, 2 ≤ p) : 1 ≤ weight l := by
  induction l with
  | nil => simp [weight]
  | cons p l ih =>
    have hp := factor_one_le (h p (by simp))
    have hl := ih (fun q hq => h q (by simp [hq]))
    change 1 ≤ factor p * weight l
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hl)]

private theorem weight_le_pow {l : List ℕ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ q ∈ l, p ≤ q) : weight l ≤ factor p ^ l.length := by
  induction l with
  | nil => simp [weight]
  | cons q l ih =>
    have hq := h q (by simp)
    have hpow := ih (fun r hr => h r (by simp [hr]))
    have hf := factor_antitone hp hq
    have hl := weight_ge_one (l:=l) (fun r hr => hp.trans (h r (by simp [hr])))
    change factor q * weight l ≤ factor p ^ (l.length+1)
    rw [pow_succ, mul_comm (factor p ^ l.length)]
    exact mul_le_mul hf hpow (by linarith) (by linarith [factor_one_le hp])

private theorem factor_pow_le {p k : ℕ} (hp : 2 ≤ p) (hk : k < p) :
    factor p ^ k ≤ (p : ℚ)/((p : ℚ)-k) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hk' : (k : ℚ) < p := by exact_mod_cast hk
  have hp0 : 0 < (p : ℚ) := by linarith
  have hinv : (1 : ℚ)/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have hb := one_add_mul_le_pow (a:=-(1/(p : ℚ))) (by linarith : -2 ≤ -(1/(p : ℚ))) k
  have hl : (1 : ℚ) + (k : ℚ) * -(1/(p : ℚ)) = ((p : ℚ)-k)/p := by field_simp; ring
  have hr : (1 : ℚ) + -(1/(p : ℚ)) = ((p : ℚ)-1)/p := by field_simp; ring
  rw [hl,hr] at hb
  have hh : 0 < ((p : ℚ)-k)/p := div_pos (by linarith) hp0
  have result := inv_anti₀ hh hb
  rw [← inv_pow, inv_div, inv_div] at result
  exact result

private theorem first_factor_bound {lo x : ℚ} {l : List ℕ} {p : ℕ}
    (hx : 0 < x) (hlo : x < lo) (hp : 2 ≤ p)
    (hf : ∀ q ∈ l, p ≤ q) (hr : lo ≤ x*weight l) :
    (p : ℚ) ≤ l.length * lo/(lo-x) := by
  have hlo' : 0 < lo := hx.trans hlo
  have hdiff : 0 < lo-x := sub_pos.mpr hlo
  apply (le_div_iff₀ hdiff).mpr
  by_cases hk : p ≤ l.length
  · have hk' : (p : ℚ) ≤ l.length := by exact_mod_cast hk
    have hp' : 0 ≤ (p : ℚ) := by positivity
    calc
      (p : ℚ) * (lo - x) ≤ (p : ℚ) * lo := by gcongr; linarith
      _ ≤ l.length * lo := by gcongr
  · have hpk : l.length < p := lt_of_not_ge hk
    have hpk' : (l.length : ℚ) < p := by exact_mod_cast hpk
    have hd : 0 < (p : ℚ)-l.length := by linarith
    have hle := (weight_le_pow hp hf).trans (factor_pow_le hp hpk)
    have he : lo ≤ x*((p : ℚ)/((p : ℚ)-l.length)) :=
      hr.trans (mul_le_mul_of_nonneg_left hle hx.le)
    rw [← mul_div_assoc] at he
    have he' := (le_div_iff₀ hd).mp he
    nlinarith only [he']

private theorem last_factor_bounds {lo hi x : ℚ} {p : ℕ} (hp : 2 ≤ p)
    (hx : x < lo) (hlo : lo ≤ hi)
    (h : lo ≤ x*factor p ∧ x*factor p ≤ hi) :
    hi/(hi-x) ≤ (p : ℚ) ∧ (p : ℚ) ≤ lo/(lo-x) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℚ)-1 := by linarith
  have hlt : x < hi := hx.trans_le hlo
  simp only [factor, ← mul_div_assoc] at h
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    have hi' := (div_le_iff₀ hp0).mp h.2
    nlinarith only [hi']
  · apply (le_div_iff₀ (sub_pos.mpr hx)).mpr
    have hlo' := (le_div_iff₀ hp0).mp h.1
    nlinarith only [hlo']

private theorem mem_interval {first last p : ℕ} (hfirst : first ≤ p) (hlast : p ≤ last) :
    p ∈ List.range' first (last+1-first) := by
  apply List.mem_range'.mpr
  exact ⟨p-first,by omega,by simp [Nat.add_sub_of_le hfirst]⟩

private def noSupport (low high : ℚ) : ℕ → ℕ → ℚ → Bool
  | 0, _, x => decide (x < low ∨ high < x)
  | 1, first, x =>
    if x < low then
      let a := max first ⌈high/(high-x)⌉₊
      let b := ⌊low/(low-x)⌋₊
      (List.range' a (b+1-a)).all fun p => decide (¬ p.Prime)
    else decide (high < x)
  | k+2, first, x =>
    if x < low then
      let b := ⌊((k+2 : ℕ) : ℚ)*low/(low-x)⌋₊
      (List.range' first (b+1-first)).all fun p =>
        if p.Prime ∧ low ≤ x*factor p^(k+2) then
          noSupport low high (k+1) (p+1) (x*factor p)
        else true
    else decide (high < x)

private theorem noSupport_sound {low high : ℚ} (hinterval : low ≤ high) (k first : ℕ)
    {x : ℚ} (hx : 0 < x) (hf : 2 ≤ first) (hcheck : noSupport low high k first x = true)
    (l : List ℕ) (hlen : l.length = k) (hs : l.Pairwise (· < ·))
    (hp : ∀ p ∈ l, first ≤ p ∧ p.Prime) : ¬ (low ≤ x*weight l ∧ x*weight l ≤ high) := by
  intro hbad
  induction k generalizing first x l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hlen
    subst l
    have hc : x < low ∨ high < x := of_decide_eq_true hcheck
    simp only [weight,List.map_nil,List.prod_nil,mul_one] at hbad
    exact hc.elim (fun h => h.not_ge hbad.1) (fun h => h.not_ge hbad.2)
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons p l =>
      have hfirst : first ≤ p := (hp p (by simp)).1
      have hp' : p.Prime := (hp p (by simp)).2
      have hp2 : 2 ≤ p := hf.trans hfirst
      by_cases hlo : x < low
      · cases k with
        | zero =>
          have hnil : l = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
          subst l
          have hpair : low ≤ x*factor p ∧ x*factor p ≤ high := by simpa [weight] using hbad
          obtain ⟨hpa,hpb⟩ := last_factor_bounds hp2 hlo hinterval hpair
          have hpMem := mem_interval (max_le hfirst (Nat.ceil_le.mpr hpa)) (Nat.le_floor hpb)
          simp only [noSupport, if_pos hlo] at hcheck
          exact (of_decide_eq_true (List.all_eq_true.mp hcheck p hpMem)) hp'
        | succ k =>
          have hbigger : ∀ q ∈ l, p < q := (List.pairwise_cons.mp hs).1
          have hbig : ∀ q ∈ p::l, p ≤ q := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact le_rfl
            · exact (hbigger q hq).le
          have hbound := first_factor_bound hx hlo hp2 hbig hbad.1
          rw [hlen] at hbound
          have hpMem := mem_interval hfirst (Nat.le_floor hbound)
          have hl := weight_le_pow hp2 hbig
          rw [hlen] at hl
          have hneed := hbad.1.trans (mul_le_mul_of_nonneg_left hl hx.le)
          simp only [noSupport, if_pos hlo] at hcheck
          have hc := List.all_eq_true.mp hcheck p hpMem
          rw [if_pos ⟨hp',hneed⟩] at hc
          have hlen' : l.length = k+1 := by simpa using hlen
          have hpos : 0 < x*factor p := mul_pos hx (by linarith [factor_one_le hp2])
          have htail (q : ℕ) (hq : q ∈ l) : p+1 ≤ q ∧ q.Prime :=
            ⟨hbigger q hq, (hp q (by simp [hq])).2⟩
          have hbad' : low ≤ (x*factor p)*weight l ∧ (x*factor p)*weight l ≤ high := by
            simpa [weight, mul_assoc] using hbad
          exact ih (p+1) hpos (by omega) hc l hlen' (List.pairwise_cons.mp hs).2 htail hbad'
      · have hw := weight_ge_one (l:=p::l) (fun q hq => hf.trans (hp q hq).1)
        have hhigh : x ≤ high := by
          exact (by simpa using mul_le_mul_of_nonneg_left hw hx.le : x ≤ x*weight (p::l)).trans hbad.2
        cases k <;> simp only [noSupport, if_neg hlo] at hcheck <;>
          exact (of_decide_eq_true hcheck).not_ge hhigh

private theorem ratio_euler {n : ℕ} (hn : 0 < n) :
    (n : ℚ)/n.totient = ∏ p ∈ n.primeFactors, factor p := by
  have hs : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    exact Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hd : (n.totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have he : (↑(∏ p ∈ n.primeFactors, (p-1)) : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [factor, Finset.prod_div_distrib]
  have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ)-1)) =
      (↑(∏ p ∈ n.primeFactors, (p-1)) : ℚ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  rw [hcast, ← Nat.cast_prod, div_eq_div_iff hd he]
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (mul_comm _ _)

private theorem ratio_of_same_support {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a.primeFactors = b.primeFactors) : (a : ℝ)/a.totient = (b : ℝ)/b.totient := by
  have hq : (a : ℚ)/a.totient = (b : ℚ)/b.totient := (ratio_euler ha).trans (by rw [h, ← ratio_euler hb])
  have he := congrArg (fun x : ℚ => (x : ℝ)) hq
  simpa only [Rat.cast_div,Rat.cast_natCast] using he

private theorem decade_witness {r b : ℕ} (hr : 1 ≤ r) (hb : 0 < b) (hbUpper : b < 10^r)
    (h3 : 3 ∣ b) : ∃ k : ℕ, 10^(r-1) ≤ k ∧ k < 10^r ∧
      (k : ℝ)/k.totient = (b : ℝ)/b.totient := by
  have hex : ∃ e : ℕ, 10^(r-1) ≤ b*3^e := by
    let e : ℕ := 10^(r-1)
    have he : e ≤ 3^e := e.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    exact ⟨e,he.trans (Nat.le_mul_of_pos_left _ hb)⟩
  let e := Nat.find hex
  have hl : 10^(r-1) ≤ b*3^e := Nat.find_spec hex
  have hbl : 0 < b*3^e := by positivity
  refine ⟨b*3^e, hl, ?_, ratio_of_same_support hbl hb ?_⟩
  · by_cases hz : e=0
    · simpa [hz] using hbUpper
    · obtain ⟨t,he⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have ht : t < Nat.find hex := by change t < e; omega
      have hprev : b*3^t < 10^(r-1) := Nat.lt_of_not_ge (Nat.find_min hex ht)
      rw [he, Nat.succ_eq_add_one, pow_succ, ← mul_assoc]
      calc
        b*3^t*3 < 10^(r-1)*3 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
        _ ≤ 10^(r-1)*10 := by gcongr; decide
        _ = 10^r := by rw [← pow_succ, Nat.sub_add_cancel hr]
  · by_cases hz : e=0
    · simp [hz]
    · rw [Nat.primeFactors_mul hb.ne' (by positivity : 3^e ≠ 0), Nat.primeFactors_pow 3 hz,
        Nat.prime_three.primeFactors]
      exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Nat.prime_three.mem_primeFactors h3 hb.ne'))

private theorem phi_window : (1618033/1000000 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < (1618034/1000000 : ℝ) := by
  have hφ := Real.goldenRatio_sq
  have h1 := Real.one_lt_goldenRatio
  constructor
  · by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.goldenRatio + 1618033/1000000 - 1 by linarith)
    nlinarith only [hφ,hprod]
  · by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.goldenRatio + 1618034/1000000 - 1 by linarith)
    nlinarith only [hφ,hprod]

private theorem product_one_le (s : Finset ℕ) (hp : ∀ p ∈ s, 2 ≤ p) :
    1 ≤ ∏ p ∈ s, factor p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp' ih =>
    rw [Finset.prod_insert hp']
    have hpf := factor_one_le (hp p (Finset.mem_insert_self ..))
    have hs := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
    nlinarith [mul_nonneg (sub_nonneg.mpr hpf) (sub_nonneg.mpr hs)]

private theorem odd_minimizer {r n : ℕ} (hr : 1 ≤ r) (hn : n ∈ M r) : ¬ 2 ∣ n := by
  intro h2
  have hn0 : 0 < n := (by positivity : 0 < 10^(r-1)).trans_le hn.1
  have htol : 0 < (n.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hn0
  have htwo : 2 ∈ n.primeFactors := Nat.prime_two.mem_primeFactors h2 hn0.ne'
  have hR : (2 : ℚ) ≤ (n : ℚ)/n.totient := by
    rw [ratio_euler hn0, ← Finset.mul_prod_erase _ _ htwo]
    have hprod : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, factor p := by
      exact product_one_le _ fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
    rw [show factor 2 = 2 by norm_num [factor]]
    linarith only [hprod]
  have h3bounds : 3 < 10^r := by
    have he : 10^1 ≤ (10 : ℕ)^r := Nat.pow_le_pow_right (by decide) hr
    omega
  obtain ⟨k,hkL,hkU,hk⟩ := decade_witness hr (by decide) h3bounds (by decide : 3 ∣ 3)
  have hdist := hn.2.2 k hkL hkU
  change |(n : ℝ)/n.totient - Real.goldenRatio| ≤ |(k : ℝ)/k.totient - Real.goldenRatio| at hdist
  rw [hk, show (3 : ℕ).totient=2 by decide] at hdist
  have hR' : (2 : ℝ) ≤ (n : ℝ)/n.totient := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hR
  have hleft : 0 ≤ (n : ℝ)/n.totient - Real.goldenRatio := by linarith [phi_window.2]
  have hright : (3 : ℝ)/2 - Real.goldenRatio ≤ 0 := by linarith [phi_window.1]
  norm_num only [Nat.cast_ofNat] at hdist
  rw [abs_of_nonneg hleft, abs_of_nonpos hright] at hdist
  linarith [phi_window.2]

private theorem narrow_minimizer {r n : ℕ} (hr : 4 ≤ r) (hn : n ∈ M r) :
    (1.6178 : ℝ) ≤ (n : ℝ)/n.totient ∧ (n : ℝ)/n.totient ≤ 1.6183 := by
  have hb : 3417 < 10^r :=
    (by decide : 3417 < 10^4).trans_le (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨k,hkL,hkU,hk⟩ := decade_witness (by omega : 1 ≤ r) (by decide) hb (by decide : 3 ∣ 3417)
  have hdist := hn.2.2 k hkL hkU
  change |(n : ℝ)/n.totient - Real.goldenRatio| ≤ |(k : ℝ)/k.totient - Real.goldenRatio| at hdist
  rw [hk, show (3417 : ℕ).totient=2112 by decide +kernel] at hdist
  norm_num only [Nat.cast_ofNat] at hdist
  have hc : (1139 : ℝ)/704 - Real.goldenRatio ≤ 0 := by linarith [phi_window.1]
  rw [abs_of_nonpos hc] at hdist
  have hl := (abs_le.mp hdist).1
  have hu := (abs_le.mp hdist).2
  constructor <;> linarith [phi_window.2]

private theorem sorted_support {n : ℕ} (hn : 0 < n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ l : List ℕ, l.length = n.primeFactors.card ∧ l.Pairwise (·<·) ∧
      (∀ p ∈ l, 5 ≤ p ∧ p.Prime) ∧ l.prod ∣ n ∧ weight l = (n : ℚ)/n.totient := by
  let l := n.primeFactors.sort (·≤·)
  have hs := n.primeFactors.pairwise_sort (·≤·)
  have hnodup : l.Nodup := n.primeFactors.sort_nodup (·≤·)
  have hsorted : l.Pairwise (·<·) :=
    (List.pairwise_and_iff.mpr ⟨hs, hnodup⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have he : l.toFinset = n.primeFactors := n.primeFactors.sort_toFinset (·≤·)
  refine ⟨l, n.primeFactors.length_sort (·≤·), hsorted, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ n.primeFactors := by rw [←he]; exact List.mem_toFinset.mpr hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    refine ⟨?_,hprime⟩
    have hdiv := Nat.dvd_of_mem_primeFactors hp'
    by_contra! hl
    interval_cases p
    · exact (by decide : ¬ (0 : ℕ).Prime) hprime
    · exact (by decide : ¬ (1 : ℕ).Prime) hprime
    · exact h2 hdiv
    · exact h3 hdiv
    · exact (by decide : ¬ (4 : ℕ).Prime) hprime
  · have hr : (∏ p ∈ l.toFinset, p) = l.prod := by
      rw [List.prod_toFinset (fun p : ℕ => p) hnodup]
      exact congrArg List.prod (List.map_id' l)
    rw [← hr,he]
    exact Nat.prod_primeFactors_dvd n
  · rw [ratio_euler hn, ← he, List.prod_toFinset _ hnodup]
    rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_four : ∀ k : Fin 5, noSupport 1.6178 1.6183 k 5 1 = true := by
  decide +kernel

private theorem at_least_five {r n : ℕ} (hr : 4 ≤ r) (hn : n ∈ M r) (h3 : ¬3∣n) :
    5 ≤ n.primeFactors.card := by
  have hpos : 0 < n := (by positivity : 0 < 10^(r-1)).trans_le hn.1
  obtain ⟨l,hl,hs,hp,_,hweight⟩ := sorted_support hpos (odd_minimizer (by omega) hn) h3
  have h := narrow_minimizer hr hn
  have hq : (1.6178 : ℚ) ≤ (n : ℚ)/n.totient ∧ (n : ℚ)/n.totient ≤ 1.6183 := by
    constructor
    · apply (Rat.cast_le (K:=ℝ)).mp
      norm_num [Rat.cast_div, Rat.cast_natCast] at h ⊢ <;> exact h.1
    · apply (Rat.cast_le (K:=ℝ)).mp
      norm_num [Rat.cast_div, Rat.cast_natCast] at h ⊢ <;> exact h.2
  by_contra! hbad
  have hcheck := checked_four ⟨l.length,by omega⟩
  have he := noSupport_sound (by norm_num : (1.6178 : ℚ) ≤ 1.6183) l.length 5
    (x:=1) (by norm_num) (by decide) hcheck l rfl hs hp
  apply he
  simpa [hweight] using hq

private theorem prime_product_bound (k a : ℕ) {l : List ℕ} (ha : 1 ≤ a)
    (hl : k ≤ l.length) (hs : l.Pairwise (·<·)) (hm : ∀ p ∈ l, a ≤ p) :
    (∏ i ∈ Finset.range k, (a+i)) ≤ l.prod := by
  induction k generalizing a l with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact Nat.succ_le_of_lt (List.prod_pos fun p hp => ha.trans (hm p hp))
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons p l =>
      have hp := hm p (by simp)
      have hrest : ∀ q ∈ l, a+1 ≤ q := by
        intro q hq
        have := (List.pairwise_cons.mp hs).1 q hq
        omega
      have hh := ih (a+1) (by omega) (by simpa using hl) (List.pairwise_cons.mp hs).2 hrest
      rw [Finset.prod_range_succ', Nat.add_zero, List.prod_cons]
      have he : (∏ i ∈ Finset.range k, (a+(i+1))) = ∏ i ∈ Finset.range k, ((a+1)+i) := by
        apply Finset.prod_congr rfl
        intro i _
        omega
      rw [he, mul_comm _ a]
      exact Nat.mul_le_mul hp hh

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_small : ∀ k : Fin 4, noSupport 1.611 1.625 k 5 1 = true := by
  decide +kernel

private theorem small_decades {r n : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 3) (hn : n ∈ M r) : 3 ∣ n := by
  by_contra h3
  have hpos : 0 < n := (by positivity : 0 < 10^(r-1)).trans_le hn.1
  have hodd := odd_minimizer hr hn
  obtain ⟨l,_,hs,hp,hprod,hweight⟩ := sorted_support hpos hodd h3
  have hnmax : n < 1000 := hn.2.1.trans_le (Nat.pow_le_pow_right (by decide) hr')
  have hnprod := Nat.le_of_dvd hpos hprod
  have hsmall : l.length < 4 := by
    by_contra! h
    have hh := prime_product_bound 4 5 (by decide) h hs (fun p hp' => (hp p hp').1)
    rw [show (∏ i ∈ Finset.range 4, (5+i)) = 1680 by decide] at hh
    omega
  by_cases h1 : r=1
  · have hbound : n < 10 := by simpa [h1] using hn.2.1
    have hlen : l.length ≤ 1 := by
      by_contra! h
      have hh := prime_product_bound 2 5 (by decide) h hs (fun p hp' => (hp p hp').1)
      rw [show (∏ i ∈ Finset.range 2, (5+i)) = 30 by decide] at hh
      omega
    have hu := weight_le_pow (by decide : 2 ≤ 5) (fun p hp' => (hp p hp').1)
    have hu' : weight l ≤ 5/4 := by
      rcases (show l.length=0 ∨ l.length=1 by omega) with h | h <;> rw [h] at hu <;>
        norm_num [factor] at hu ⊢ <;> linarith
    have huR : (n : ℝ)/n.totient ≤ 5/4 := by
      rw [hweight] at hu'
      push_cast at *
      simpa [Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hu'
    have hdist := hn.2.2 3 (by simp [h1]) (by norm_num [h1])
    change |(n : ℝ)/n.totient - Real.goldenRatio| ≤ |(3 : ℝ)/(3 : ℕ).totient - Real.goldenRatio| at hdist
    rw [show (3 : ℕ).totient=2 by decide] at hdist
    norm_num only [Nat.cast_ofNat] at hdist
    have hleft : (n : ℝ)/n.totient - Real.goldenRatio ≤ 0 := by linarith [phi_window.1]
    have hright : (3 : ℝ)/2 - Real.goldenRatio ≤ 0 := by linarith [phi_window.1]
    rw [abs_of_nonpos hleft, abs_of_nonpos hright] at hdist
    linarith
  · have hb : 39 < 10^r := (by decide : 39 < 10^2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨k,hkL,hkU,hk⟩ := decade_witness hr (by decide) hb (by decide : 3 ∣ 39)
    have hdist := hn.2.2 k hkL hkU
    change |(n : ℝ)/n.totient - Real.goldenRatio| ≤ |(k : ℝ)/k.totient - Real.goldenRatio| at hdist
    rw [hk, show (39 : ℕ).totient=24 by decide] at hdist
    norm_num only [Nat.cast_ofNat] at hdist
    have hright : 0 ≤ (13 : ℝ)/8 - Real.goldenRatio := by linarith [phi_window.2]
    rw [abs_of_nonneg hright] at hdist
    have hl := (abs_le.mp hdist).1
    have hu := (abs_le.mp hdist).2
    have hw : (1.611 : ℝ) ≤ (n : ℝ)/n.totient ∧ (n : ℝ)/n.totient ≤ 1.625 := by
      constructor <;> linarith [phi_window.1]
    have hQ : (1.611 : ℚ) ≤ (n : ℚ)/n.totient ∧ (n : ℚ)/n.totient ≤ 1.625 := by
      constructor
      · apply (Rat.cast_le (K:=ℝ)).mp
        norm_num [Rat.cast_div, Rat.cast_natCast] at hw ⊢ <;> exact hw.1
      · apply (Rat.cast_le (K:=ℝ)).mp
        norm_num [Rat.cast_div, Rat.cast_natCast] at hw ⊢ <;> exact hw.2
    have hcheck := checked_small ⟨l.length,hsmall⟩
    have he := noSupport_sound (by norm_num : (1.611 : ℚ) ≤ 1.625) l.length 5
      (x:=1) (by norm_num) (by decide) hcheck l rfl hs hp
    apply he
    simpa [hweight] using hQ

/-- Larger odd minimizers with at least five distinct prime divisors, including five. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n ∈ M r,
    ¬ 2 ∣ n → 5 ≤ n.primeFactors.card → 5 ∣ n → 3 ∣ n

/-- Larger odd minimizers with at least five distinct prime divisors, excluding five. -/
def H2 : Prop := ∀ r : ℕ, 4 ≤ r → ∀ n ∈ M r,
    ¬ 2 ∣ n → 5 ≤ n.primeFactors.card → ¬ 5 ∣ n → 3 ∣ n

theorem main : H1 → H2 → OMA.R_oeis_a065657_R1.H2 := by
  intro hfive hother r hr n hn
  by_cases hsr : r ≤ 3
  · exact small_decades hr hsr hn
  by_contra h3
  have hr4 : 4 ≤ r := by omega
  have hodd := odd_minimizer hr hn
  have hcard := at_least_five hr4 hn h3
  by_cases h5 : 5 ∣ n
  · exact h3 (hfive r hr4 n hn hodd hcard h5)
  · exact h3 (hother r hr4 n hn hodd hcard h5)

end OMA.R_oeis_a065657_R1_H2_R1
