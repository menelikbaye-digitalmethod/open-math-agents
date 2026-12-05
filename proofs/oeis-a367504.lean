import OMAStatements.S_oeis_a367504

/-!
The terms of an infinite admissible sequence are even. Along the proposed
sequence, write each term after 2 as 2qt, where q is its largest prime factor.
Every prime factor of an integer in [1,t] is at most q. A change to a larger
prime r can first occur at the next coefficient r, yielding the new
representation 2rq. The same property forces any attempted downward move to
continue downward until positivity fails.
-/

namespace OMA.A367504

open OMA.S_oeis_a367504 (greatestPrimeFactor IsCommasSequence proposed)

private theorem gpf_positive (n : ℕ) : 0 < greatestPrimeFactor n := by
  unfold greatestPrimeFactor
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem gpf_valid {n : ℕ} (hn : 1 < n) : (greatestPrimeFactor n).Prime ∧ greatestPrimeFactor n ∣ n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
  have hmax : n.minFac ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hm
  have hsup : greatestPrimeFactor n = n.primeFactors.sup id := by
    unfold greatestPrimeFactor
    have hp₂ := hp.two_le
    exact max_eq_right (by omega)
  obtain ⟨p, hmem, hp'⟩ := Finset.sup_mem_of_nonempty (f := id) ⟨_, hm⟩
  change p = n.primeFactors.sup id at hp'
  rw [hsup, ← hp']
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem⟩

private theorem gpf_dvd {n : ℕ} (hn : 0 < n) : greatestPrimeFactor n ∣ n := by
  by_cases h : n = 1
  · subst n
    simp [greatestPrimeFactor]
  · exact (gpf_valid (by omega)).2

private theorem le_gpf {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    p ≤ greatestPrimeFactor n := by
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩
  exact (Finset.le_sup (f := id) hm).trans (le_max_right _ _)

private theorem gpf_eq {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n)
    (hbound : ∀ p, p.Prime → p ∣ n → p ≤ q) : greatestPrimeFactor n = q := by
  apply le_antisymm _ (le_gpf hn hq hd)
  unfold greatestPrimeFactor
  have hq₂ := hq.two_le
  refine max_le (by omega) (Finset.sup_le_iff.mpr ?_)
  intro p hp
  exact hbound p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

private theorem gpf_two : greatestPrimeFactor 2 = 2 := by
  apply gpf_eq (by decide) Nat.prime_two dvd_rfl
  intro p _ hd
  exact Nat.le_of_dvd (by decide) hd

private theorem minFac_mod_two (n : ℕ) : n.minFac % 2 = n % 2 := by
  by_cases h : 2 ∣ n
  · rw [(Nat.minFac_eq_two_iff n).mpr h, Nat.mod_eq_zero_of_dvd h]
  · have hf : ¬ 2 ∣ n.minFac := fun hh => h (hh.trans (Nat.minFac_dvd n))
    rw [Nat.dvd_iff_mod_eq_zero] at h hf
    omega

private theorem all_even {a : ℕ → ℕ} (ha : IsCommasSequence a) (n : ℕ) :
    2 ∣ a n := by
  by_contra h
  have hq : ¬ 2 ∣ greatestPrimeFactor (a n) := fun hh => h (hh.trans (gpf_dvd (ha.2.1 n)))
  rw [Nat.dvd_iff_mod_eq_zero] at h hq
  have hx : a n % 2 = 1 := by omega
  have hg : greatestPrimeFactor (a n) % 2 = 1 := by omega
  have hd := congrArg (fun k : ℕ => k % 2) (ha.2.2 n)
  change (greatestPrimeFactor (a n) * (a (n+1)).minFac) % 2 = Nat.dist (a (n+1)) (a n) % 2 at hd
  rw [Nat.mul_mod, hg, minFac_mod_two, one_mul, Nat.mod_mod] at hd
  rcases le_total (a (n+1)) (a n) with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle] at hd
    omega
  · rw [Nat.dist_eq_sub_of_le_right hle] at hd
    omega

private theorem next_cases {a : ℕ → ℕ} (ha : IsCommasSequence a) (n : ℕ) :
    a (n+1) = a n + 2*greatestPrimeFactor (a n) ∨ a (n+1) + 2*greatestPrimeFactor (a n) = a n := by
  have hd := ha.2.2 n
  rw [(Nat.minFac_eq_two_iff _).mpr (all_even ha (n+1)), Nat.mul_comm _ 2] at hd
  rcases le_total (a (n+1)) (a n) with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle] at hd
    exact Or.inr (by omega)
  · rw [Nat.dist_eq_sub_of_le_right hle] at hd
    exact Or.inl (by omega)

private def SmoothThrough (q t : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime → p ∣ j → p ≤ q

private theorem gpf_scaled {q t : ℕ} (hq : q.Prime) (ht : 0 < t)
    (hs : SmoothThrough q t) : greatestPrimeFactor (2*q*t) = q := by
  apply gpf_eq (Nat.mul_pos (Nat.mul_pos (by decide) hq.pos) ht) hq ⟨2*t, by ring⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases hp.dvd_mul.mp hd with hd | hd
    · have he := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd
      simpa only [he] using hq.two_le
    · exact le_of_eq ((Nat.dvd_prime_two_le hq hp.two_le).mp hd)
  · exact hs t ht le_rfl p hp hd

private theorem proposed_pos (n : ℕ) : 0 < proposed n := by
  induction n with
  | zero => decide
  | succ n ih => rw [proposed]; omega

private theorem proposed_even (n : ℕ) : 2 ∣ proposed n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [proposed]
    exact Nat.dvd_add ih ⟨_, rfl⟩

private theorem proposed_mono : StrictMono proposed := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hg := gpf_positive (proposed n)
  rw [proposed]
  omega

private theorem proposed_phase (n : ℕ) :
    ∃ q t : ℕ, q.Prime ∧ 2 < q ∧ 0 < t ∧
      proposed (n+1) = 2*q*t ∧ greatestPrimeFactor (proposed (n+1)) = q ∧ SmoothThrough q t := by
  induction n with
  | zero =>
    have hs : SmoothThrough 3 1 := by
      intro j hj hj₁ p _ hd
      exact (Nat.le_of_dvd hj hd).trans (hj₁.trans (by decide))
    have hx : proposed (0+1) = 2*3*1 := by norm_num [proposed, gpf_two]
    refine ⟨3,1,Nat.prime_three,by decide,by decide,hx,?_,hs⟩
    rw [hx]
    exact gpf_scaled Nat.prime_three (by decide) hs
  | succ n ih =>
    obtain ⟨q,t,hq,hq₂,ht,hx,hg,hs⟩ := ih
    let x := proposed (n+1+1)
    have hx' : x = 2*q*(t+1) := by
      unfold x
      rw [proposed, hg, hx]
      ring
    have hx₀ : 0 < x := proposed_pos _
    have hx₁ : 1 < x := by
      have htwo := proposed_even (n+1+1)
      change 2 ∣ x at htwo
      exact lt_of_lt_of_le Nat.one_lt_two (Nat.le_of_dvd hx₀ htwo)
    let r := greatestPrimeFactor x
    have hr : r.Prime ∧ r ∣ x := gpf_valid hx₁
    have hqr : q ≤ r := le_gpf hx₀ hq ⟨2*(t+1), by rw [hx']; ring⟩
    change ∃ q t : ℕ, q.Prime ∧ 2 < q ∧ 0 < t ∧
      x = 2*q*t ∧ greatestPrimeFactor x = q ∧ SmoothThrough q t
    by_cases he : r = q
    · refine ⟨q,t+1,hq,hq₂,by omega,hx',he,?_⟩
      intro j hj hj₁ p hp hd
      by_cases htj : j ≤ t
      · exact hs j hj htj p hp hd
      · have hj' : j = t+1 := by omega
        have hpx : p ∣ x := by
          rw [hx', ← hj']
          exact hd.trans ⟨2*q, by ring⟩
        have hpq := le_gpf hx₀ hp hpx
        change p ≤ r at hpq
        simpa only [he] using hpq
    · have hlt : q < r := lt_of_le_of_ne hqr (Ne.symm he)
      have hrd : r ∣ 2*q*(t+1) := hx' ▸ hr.2
      have hrt : r ∣ t+1 := by
        rcases hr.1.dvd_mul.mp hrd with hd | hd
        · rcases hr.1.dvd_mul.mp hd with hd | hd
          · have h := Nat.le_of_dvd (by decide : 0 < 2) hd
            omega
          · have h := Nat.le_of_dvd hq.pos hd
            omega
        · exact hd
      have hr₁ : r ≤ t+1 := Nat.le_of_dvd (by omega) hrt
      have hr₀ : t < r := by
        by_contra! h
        exact (not_le_of_gt hlt) (hs r hr.1.pos h r hr.1 dvd_rfl)
      have he' : t+1 = r := by omega
      refine ⟨r,q,hr.1,by omega,hq.pos,?_,rfl,?_⟩
      · rw [hx',he']
        ring
      · intro j hj hj₁ p _ hd
        exact (Nat.le_of_dvd hj hd).trans (hj₁.trans hlt.le)

private theorem descending_impossible {a : ℕ → ℕ} (ha : IsCommasSequence a)
    {q : ℕ} (hq : q.Prime) (t : ℕ) :
    ∀ n, SmoothThrough q t → a n = 2*q*(t+1) → a (n+1) = 2*q*t → False := by
  induction t with
  | zero =>
    intro n _ _ hc
    have hp := ha.2.1 (n+1)
    rw [hc, mul_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  | succ t ih =>
    intro n hs hp hc
    have hg : greatestPrimeFactor (a (n+1)) = q := by
      rw [hc]
      exact gpf_scaled hq (Nat.zero_lt_succ t) hs
    have hsplit : 2*q*(t+1) = 2*q*t+2*q := by ring
    have hsplit' : 2*q*(t+1+1) = 2*q*(t+1)+2*q := by ring
    obtain h | h := next_cases ha (n+1)
    · rw [hg,hc, ← hsplit', ← hp] at h
      have hn : n+1+1 = n := ha.1 h
      omega
    · rw [hg,hc,hsplit] at h
      have hnext : a (n+1+1) = 2*q*t := by omega
      exact ih (n+1) (fun j hj hjt => hs j hj (by omega)) hc hnext

private theorem proposed_valid : IsCommasSequence proposed := by
  refine ⟨proposed_mono.injective, proposed_pos, fun n => ?_⟩
  rw [(Nat.minFac_eq_two_iff _).mpr (proposed_even (n+1))]
  rw [Nat.dist_eq_sub_of_le_right (proposed_mono.monotone (Nat.le_succ n))]
  rw [proposed, Nat.add_sub_cancel_left, Nat.mul_comm]

private theorem proposed_le {a : ℕ → ℕ} (ha : IsCommasSequence a) (n : ℕ)
    (hprefix : ∀ i < n, proposed i = a i) : proposed n ≤ a n := by
  cases n with
  | zero => exact Nat.le_of_dvd (ha.2.1 0) (all_even ha 0)
  | succ n =>
    have he := hprefix n (Nat.lt_succ_self n)
    obtain h | h := next_cases ha n
    · rw [proposed,he,h]
    · have hd : a (n+1)+2*greatestPrimeFactor (proposed n) = proposed n := by
        rw [he]
        exact h
      cases n with
      | zero =>
        have hx : proposed 0 = 2 := rfl
        have hg := gpf_two
        rw [hx,hg] at hd
        omega
      | succ n =>
        obtain ⟨q,t,hq,_,ht,hp,hg,hs⟩ := proposed_phase n
        obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
        subst t
        rw [hg,hp] at hd
        have hsplit : 2*q*(u+1) = 2*q*u+2*q := by ring
        rw [hsplit] at hd
        have hn : a (n+1) = 2*q*(u+1) := he.symm.trans hp
        have hn' : a (n+1+1) = 2*q*u := by omega
        exact (descending_impossible ha hq u (n+1)
          (fun j hj hju => hs j hj (by omega)) hn hn').elim

end OMA.A367504

theorem OMA.solution : type_of% @OMA.S_oeis_a367504.main := by
  exact ⟨OMA.A367504.proposed_valid, fun a ha n => OMA.A367504.proposed_le ha n⟩
