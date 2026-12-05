import OMAStatements.S_oeis_a062854

namespace OMA.R_oeis_a062854_R1

open OMA.S_oeis_a062854 Finset Real

/-- The finite verification below the threshold of Dusart's estimate. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n < 5393 → (n:ℝ) / log (n:ℝ) < a n

/-- Dusart's explicit prime-counting lower bound on the natural inputs. -/
def H2 : Prop := ∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting


section


private lemma table_mono {n m : ℕ} (h : n ≤ m) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1*p.2) ⊆
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).image fun p : ℕ × ℕ => p.1*p.2) := by
  apply Finset.image_subset_image
  exact Finset.product_subset_product (Finset.Icc_subset_Icc_right h) (Finset.Icc_subset_Icc_right h)

private lemma last_multiple_bound {n p x : ℕ} (hx : x ≤ n) (hp : p ∣ x) :
    x ≤ p*(n/p) := by
  obtain ⟨k,rfl⟩ := hp
  by_cases h : 0 < p
  · apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le h).mpr
    rwa [mul_comm]
  · simp [show p=0 by omega]

private lemma last_multiple_new {n p : ℕ} (hp : p.Prime) (hpn : p≤n) :
    let k := p*(n/p)
    n*k ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1*p.2) \
       ((Finset.Icc 1 (n-1) ×ˢ Finset.Icc 1 (n-1)).image fun p : ℕ × ℕ => p.1*p.2) := by
  let k := p*(n/p)
  have kn : k≤n := Nat.mul_div_le _ _
  have kp : 0<k := Nat.mul_pos hp.pos (Nat.div_pos hpn hp.pos)
  have hnd : n-1<n := by omega
  rw [Finset.mem_sdiff]
  constructor
  · exact Finset.mem_image.mpr ⟨(n,k),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,Finset.mem_Icc.mpr ⟨kp,kn⟩⟩,rfl⟩
  · intro hin
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hin
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx := (Finset.mem_Icc.mp hx).2
    have hy := (Finset.mem_Icc.mp hy).2
    change x*y=n*k at he
    have hd : p ∣ x*y := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hs : x*y ≤ (n-1)*k := by
      rcases hp.dvd_mul.mp hd with hx' | hy'
      · rw [mul_comm]
        exact Nat.mul_le_mul hy (last_multiple_bound (by omega) hx')
      · exact Nat.mul_le_mul hx (last_multiple_bound (by omega) hy')
    exact (not_lt_of_ge (he ▸ hs)) (Nat.mul_lt_mul_of_pos_right hnd kp)

private lemma last_multiple_injective {n : ℕ} (hn : 0 < n) :
    Set.InjOn (fun p => n*(p*(n/p))) ↑((Finset.Ioc n.sqrt n).filter Nat.Prime) := by
  intro p hp q hq he
  change p ∈ (Finset.Ioc n.sqrt n).filter Nat.Prime at hp
  change q ∈ (Finset.Ioc n.sqrt n).filter Nat.Prime at hq
  obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqn,hq⟩ := Finset.mem_filter.mp hq
  have hp2 := Nat.sqrt_lt.mp (Finset.mem_Ioc.mp hpn).1
  have hq2 := Nat.sqrt_lt.mp (Finset.mem_Ioc.mp hqn).1
  have t : p*(n/p)=q*(n/q) := Nat.eq_of_mul_eq_mul_left hn he
  by_contra hh
  have hcop : Nat.Coprime p q := by simpa using Nat.coprime_pow_primes 1 1 hp hq hh
  have hd : p*q ∣ p*(n/p) :=
    hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_right _ _) (t.symm ▸ dvd_mul_right _ _)
  have hpos := Nat.mul_pos hp.pos (Nat.div_pos (Finset.mem_Ioc.mp hpn).2 hp.pos)
  have hle := (Nat.le_of_dvd hpos hd).trans (Nat.mul_div_le _ _)
  rcases le_total p q with hpq | hqp
  · have := Nat.mul_le_mul_left p hpq
    omega
  · have := Nat.mul_le_mul_right q hqp
    omega

/-- The largest row multiplier divisible by each prime above √n creates a
distinct table entry that could not occur in the preceding table. -/
theorem large_prime_bound (n : ℕ) (hn : 0 < n) :
    ((Finset.Ioc n.sqrt n).filter Nat.Prime).card ≤ a n := by
  classical
  let S := (Finset.Ioc n.sqrt n).filter Nat.Prime
  let T := fun n => (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1*p.2
  have hs : S.image (fun p => n*(p*(n/p))) ⊆ T n \ T (n-1) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have hp' := Finset.mem_filter.mp hp
    exact last_multiple_new hp'.2 (Finset.mem_Ioc.mp hp'.1).2
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn (last_multiple_injective hn),
      Finset.card_sdiff_of_subset (table_mono (Nat.sub_le n 1))] at hc
  exact hc

private lemma pi_under_bound (n : ℕ) (hn : 0 < n) :
    n.primeCounting ≤ a n + n.sqrt := by
  have hS : n.sqrt.primesLE ⊆ n.primesLE := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.1.trans (Nat.sqrt_le_self n),h.2⟩
  have hT : n.primesLE \ n.sqrt.primesLE = (Finset.Ioc n.sqrt n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Ioc]
    by_cases h : p.Prime <;> simp [h] <;> omega
  have hcard := Finset.card_sdiff_of_subset hS
  rw [hT,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hcard
  have hl := large_prime_bound n hn
  have hpi (m : ℕ) : m.primeCounting ≤ m := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hf : m.primesLE ⊆ Finset.Icc 1 m := by
      intro p hp
      obtain ⟨hp1,hpm⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hpm.pos,hp1⟩
    simpa using Finset.card_le_card hf
  have hm := Nat.monotone_primeCounting (Nat.sqrt_le_self n)
  have hs := hpi n.sqrt
  omega

private lemma half_log_margin {x : ℝ} (hx : 4096 ≤ x) :
    log x * (log x-1) < exp (log x/2) := by
  let t := 12 * log (2 : ℝ)
  let u := log x-t
  have hx0 : 0 < x := by linarith
  have ht_eq : t = log (4096 : ℝ) := by
    dsimp [t]
    rw [show (4096:ℝ)=2^12 by norm_num, Real.log_pow]
    norm_num
  have hu : 0 ≤ u := by
    dsimp [u]
    rw [ht_eq]
    exact sub_nonneg.mpr ((Real.log_le_log_iff (by norm_num) hx0).mpr hx)
  have ht_le : t ≤ 42/5 := by dsimp [t]; linarith [Real.log_two_lt_d9]
  have ht_lo : 1 < t := by dsimp [t]; linarith [Real.log_two_gt_d9]
  have he : exp (log x/2) = 64*exp (u/2) := by
    have eq : log x/2 = t/2+u/2 := by dsimp [u]; ring
    rw [eq,Real.exp_add]
    have et : t/2 = log (64 : ℝ) := by
      dsimp [t]
      rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
      push_cast
      ring
    rw [et, Real.exp_log (by norm_num)]
  have hpoly : 1+u/2+(u/2)^2/2 ≤ exp (u/2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u/2) 3
    simp [Finset.sum_range_succ,add_assoc] at h
    convert h using 1; ring
  have hl : log x = t+u := by dsimp [u]; ring
  have H : (t+u)*(t+u-1) ≤ (42/5+u)*(37/5+u) := by
    apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [he,hl]
  refine H.trans_lt ?_
  nlinarith [sq_nonneg u]

private lemma large_from_dusart {n : ℕ} (hn : 5393 ≤ n)
    (hd : (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting) :
    (n:ℝ)/log (n:ℝ) < a n := by
  have hpos : 0 < (n:ℝ) := by positivity
  have hx : (4096:ℝ) ≤ n := by exact_mod_cast (show 4096 ≤ n by omega)
  have hl : 1 < log (n:ℝ) := by
    have h := (Real.log_le_log_iff (by norm_num : 0<(4096:ℝ)) hpos).mpr hx
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let w := exp (log (n:ℝ)/2)
  have hw : 0 < w := Real.exp_pos _
  have hw2 : w^2 = (n:ℝ) := by
    dsimp [w]
    rw [pow_two,← Real.exp_add,show log (n:ℝ)/2+log (n:ℝ)/2=log (n:ℝ) by ring,Real.exp_log hpos]
  have hsq : (n.sqrt : ℝ) ≤ w := by
    have hss : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    nlinarith
  have hcount : (n.primeCounting:ℝ) ≤ (a n:ℝ) + n.sqrt := by exact_mod_cast pi_under_bound n (by omega)
  have hm : w*(log (n:ℝ)*(log (n:ℝ)-1)) < n := by
    have e := mul_lt_mul_of_pos_left (half_log_margin hx) hw
    nlinarith
  have hdiv : w < (n:ℝ)/(log (n:ℝ)*(log (n:ℝ)-1)) :=
    (lt_div_iff₀ (by positivity)).mpr hm
  have diff : (n:ℝ)/(log (n:ℝ)-1) - (n:ℝ)/log (n:ℝ) =
      (n:ℝ)/(log (n:ℝ)*(log (n:ℝ)-1)) := by
    field_simp [ne_of_gt (show 0 < log (n:ℝ) by linarith), ne_of_gt (show 0 < log (n:ℝ)-1 by linarith)]
    ring
  linarith


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062854.main := by
  intro h1 h2 n hn
  by_cases h : 5393 ≤ n
  · exact large_from_dusart h (h2 n h)
  · exact h1 n hn (by omega)

end
end OMA.R_oeis_a062854_R1
