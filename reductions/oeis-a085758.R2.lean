import OMAStatements.S_oeis_a085758

-- Credit: @perturbedmuffin
-- The prime exchanges below use the Carmichael–Klee argument from Ford, Section 7.3.
-- The initial divisibility argument is adapted from loopstudioapp's R1 reduction.
-- The prime exchange lemmas are adapted from the reduction by marcusbuffett.

open scoped BigOperators

namespace OMA.R_oeis_a085758_R2

open Nat

private lemma thirtysix_dvd_of_unique {x : ℕ} (hx : 0 < x)
    (huniq : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 36 ∣ x := by
  -- `x` is even
  have hx2 : 2 ∣ x := by
    by_contra h
    have hcop : Nat.Coprime 2 x := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h
    have := huniq (2 * x) (by omega) (by rw [Nat.totient_mul hcop, Nat.totient_two, one_mul])
    omega
  obtain ⟨u, rfl⟩ := hx2
  -- `u` is even
  have hu2 : 2 ∣ u := by
    by_contra h
    have hcop : Nat.Coprime 2 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h
    have := huniq u (by omega)
      (by rw [Nat.totient_mul hcop, Nat.totient_two, one_mul])
    omega
  obtain ⟨v, rfl⟩ := hu2
  -- `3 ∣ x`
  have h3 : 3 ∣ v := by
    by_contra h
    have hcop : Nat.Coprime 3 (2 * v) := by
      apply Nat.Coprime.mul_right
      · norm_num
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h
    have e1 : Nat.totient (3 * (2 * v)) = 2 * Nat.totient (2 * v) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
    have e2 : Nat.totient (2 * (2 * v)) = 2 * Nat.totient (2 * v) :=
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 v)
    have := huniq (3 * (2 * v)) (by omega) (by rw [e1, ← e2])
    omega
  obtain ⟨w, rfl⟩ := h3
  -- `9 ∣ x`
  have h9 : 3 ∣ w := by
    by_contra h
    have hcop : Nat.Coprime 3 (4 * w) := by
      apply Nat.Coprime.mul_right
      · norm_num
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h
    have e1 : Nat.totient (2 * (2 * (3 * w))) = 2 * Nat.totient (4 * w) := by
      rw [show 2 * (2 * (3 * w)) = 3 * (4 * w) by ring, Nat.totient_mul hcop,
        Nat.totient_prime Nat.prime_three]
    have e2 : Nat.totient (2 * (4 * w)) = 2 * Nat.totient (4 * w) :=
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨2 * w, by ring⟩
    have := huniq (2 * (4 * w)) (by omega) (by rw [e2, ← e1])
    omega
  obtain ⟨z, rfl⟩ := h9
  exact ⟨z, by ring⟩

private lemma force_if_unique {x p : ℕ} (hx : 0 < x)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (h : (∃ y : ℕ, y ≠ x ∧ y.totient = x.totient) ∨ p ^ 2 ∣ x) : p ^ 2 ∣ x := by
  rcases h with ⟨y, hne, hφ⟩ | hp
  · have hy : 0 < y := Nat.totient_pos.mp (hφ.symm ▸ Nat.totient_pos.mpr hx)
    exact (hne (hu y hy hφ)).elim
  · exact hp

private lemma totient_mul_retaining_primes (a b : ℕ)
    (support : ∀ q, q.Prime → q ∣ a → q ∣ b) :
    (a*b).totient = a*b.totient := by
  revert b support
  induction a using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro b support
    have hb : p ∣ b := support p hp (dvd_mul_right p a)
    have hab : p ∣ a*b := dvd_mul_of_dvd_right hb a
    have hs : ∀ q, q.Prime → q ∣ a → q ∣ b :=
      fun q hq hqa ↦ support q hq (dvd_mul_of_dvd_right hqa p)
    simp only [Nat.mul_assoc,totient_mul_of_prime_of_dvd hp hab,ih b hs]

private lemma forced_square {n d e r p : ℕ} (hn : 0 < n) (prime : p.Prime)
    (split : n = d*(e*r)) (cop : d.Coprime (e*r))
    (suppE : ∀ q, q.Prime → q ∣ e → q ∣ r) (factor : p-1 = e*d.totient)
    (suppP : ∀ q, q.Prime → q ∣ p-1 → q ∣ n) :
    (∃ y : ℕ, y ≠ n ∧ y.totient = n.totient) ∨ p^2 ∣ n := by
  by_cases sq : p^2 ∣ n
  · exact Or.inr sq
  left
  have two := prime.two_le
  by_cases divides : p ∣ n
  · obtain ⟨k,hnk⟩ := divides
    have notDiv : ¬ p ∣ k := by
      rintro ⟨t,ht⟩
      exact sq ⟨t,by rw [hnk,ht]; ring⟩
    have kp : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [hnk,h,Nat.mul_zero] at hn
        omega
      · exact h
    have support (q : ℕ) (hq : q.Prime) (hd : q ∣ p-1) : q ∣ k := by
      have qlt : q < p := by
        have := Nat.le_of_dvd (by omega : 0 < p-1) hd
        omega
      have qNot : ¬ q ∣ p := fun h ↦ (Nat.ne_of_lt qlt) ((Nat.dvd_prime_two_le prime hq.two_le).mp h)
      have div := suppP q hq hd
      rw [hnk] at div
      exact (hq.dvd_mul.mp div).resolve_left qNot
    refine ⟨(p-1)*k,Nat.ne_of_lt ?_,?_⟩
    · rw [hnk]
      exact Nat.mul_lt_mul_of_pos_right (by omega) kp
    · rw [hnk,totient_mul_retaining_primes _ _ support,
        totient_mul_of_prime_of_not_dvd prime notDiv]
  · have notDiv : ¬ p ∣ r :=
      fun hr ↦ divides (split ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr e) d)
    refine ⟨p*r,?_ ,?_⟩
    · intro eq
      exact divides (eq ▸ dvd_mul_right p r)
    · calc
        (p*r).totient = (p-1)*r.totient := totient_mul_of_prime_of_not_dvd prime notDiv
        _ = (d*(e*r)).totient := by
          rw [factor,totient_mul cop,totient_mul_retaining_primes _ _ suppE]
          ring
        _ = n.totient := congrArg Nat.totient split.symm

private lemma low_three {n e p : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (low : ¬ 27 ∣ n)
    (hd : 9*e^2 ∣ n) (prime : p.Prime) (pval : p-1=e*6) :
    (∃ y : ℕ, y ≠ n ∧ y.totient = n.totient) ∨ p^2 ∣ n := by
  obtain ⟨a,ha⟩ := hd
  have fullSplit : n=9*(e*(e*a)) := by rw [ha]; ring
  have no3 : ¬ 3 ∣ e*(e*a) := by
    rintro ⟨t,ht⟩
    exact low ⟨t,by rw [fullSplit,ht]; ring⟩
  have cop : (9 : ℕ).Coprime (e*(e*a)) :=
    ((prime_three.coprime_iff_not_dvd).mpr no3).pow_left 2
  apply forced_square hn prime fullSplit cop
  · intro q _ hq
    exact dvd_trans hq (dvd_mul_right e a)
  · have v : (9 : ℕ).totient = 6 := by decide
    rwa [v]
  · intro q hq hdiv
    rw [pval] at hdiv
    rcases hq.dvd_mul.mp hdiv with x | x
    · exact dvd_trans x ⟨9*e*a,by rw [fullSplit]; ring⟩
    · exact dvd_trans x h6

private lemma unit_factor {n e f p : ℕ} (hn : 0 < n) (hd : e*f ∣ n)
    (prime : p.Prime) (val : p-1=e) (cover : ∀ q, q.Prime → q ∣ e → q ∣ f) :
    (∃ y : ℕ, y ≠ n ∧ y.totient = n.totient) ∨ p^2 ∣ n := by
  obtain ⟨a,ha⟩ := hd
  have fullSplit : n=1*(e*(f*a)) := by rw [ha]; ring
  apply forced_square hn prime fullSplit (coprime_one_left _)
  · intro q hq hq'
    exact dvd_trans (cover q hq hq') (dvd_mul_right f a)
  · simpa only [totient_one,Nat.mul_one] using val
  · intro q _ hq
    rw [val] at hq
    exact dvd_trans hq ⟨f*a,by simpa using fullSplit⟩

private lemma high_three {n e p : ℕ} (hn : 0 < n) (hd : (3*e)*e ∣ n)
    (prime : p.Prime) (val : p-1=3*e) (e3 : 3 ∣ e) :
    (∃ y : ℕ, y ≠ n ∧ y.totient = n.totient) ∨ p^2 ∣ n :=
  unit_factor hn hd prime val (fun _q hq hq' ↦
    (hq.dvd_mul.mp hq').elim (fun x ↦ dvd_trans x e3) id)

private lemma squared_product_dvd {x : ℕ} (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (hsq : ∀ p ∈ T, p^2 ∣ x) : (∏ p ∈ T, p)^2 ∣ x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hm ih =>
    have pp := hp p (Finset.mem_insert_self _ _)
    have hpT : ∀ q ∈ T, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes pp (hpT q hq)).2 (fun h => hm (h ▸ hq))
    rw [Finset.prod_insert hm, mul_pow]
    exact (hcop.pow 2 2).mul_dvd_of_dvd_of_dvd (hsq p (Finset.mem_insert_self _ _))
      (ih hpT (fun q hq => hsq q (Finset.mem_insert_of_mem hq)))

private lemma coprime_six_product (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    Nat.Coprime 6 (∏ p ∈ T, p) := by
  apply Nat.Coprime.prod_right
  intro p hm
  obtain ⟨hpp, h5⟩ := hp p hm
  exact ((Nat.coprime_primes Nat.prime_two hpp).2 (by omega)).mul_left
    ((Nat.coprime_primes Nat.prime_three hpp).2 (by omega))

/-- There is no closed prime set for the replacements when the exponent of three is two. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) → 7 ∈ S → 13 ∈ S → 43 ∈ S →
    ∃ T ⊆ S, let k := ∏ p ∈ T, p;
      ((6 * k + 1).Prime ∧ 6 * k + 1 ∉ S) ∨ ((12 * k + 1).Prime ∧ 12 * k + 1 ∉ S)

/-- There is no closed prime set for the replacements when the exponent of three is higher. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) → 7 ∈ S → 19 ∈ S → 43 ∈ S →
    ∃ T ⊆ S, let k := ∏ p ∈ T, p;
      ((6 * k + 1).Prime ∧ 6 * k + 1 ∉ S) ∨ ((18 * k + 1).Prime ∧ 18 * k + 1 ∉ S)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085758.main := by
  intro low high ⟨m, x, hx, hφ, huniq⟩
  classical
  have hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x :=
    fun y hy h => huniq y hy (h.trans hφ)
  have h36 := thirtysix_dvd_of_unique hx hu
  have h6 : 6 ∣ x := dvd_trans (by decide : 6 ∣ 36) h36
  have h7 : 7 ^ 2 ∣ x := force_if_unique hx hu
    (unit_factor (e := 6) (f := 6) hx h36 (by decide) (by decide) (fun _ _ h => h))
  have h1764 : 1764 ∣ x := (by decide : Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h7
  have h43 : 43 ^ 2 ∣ x := force_if_unique hx hu
    (unit_factor (e := 42) (f := 42) hx h1764 (by decide) (by decide) (fun _ _ h => h))
  let S := x.divisors.filter (fun p => p.Prime ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
  have hmem (p : ℕ) : p ∈ S ↔ p.Prime ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
    change p ∈ x.divisors.filter _ ↔ _
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨Nat.mem_divisors.mpr ⟨?_, hx.ne'⟩, h⟩⟩
    exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h.2.2
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p :=
    ⟨((hmem p).mp hp).1, ((hmem p).mp hp).2.1⟩
  have hs7 : 7 ∈ S := (hmem _).mpr ⟨by decide, by decide, h7⟩
  have hs43 : 43 ∈ S := (hmem _).mpr ⟨by decide, by decide, h43⟩
  have hprod (T : Finset ℕ) (hT : T ⊆ S) : (∏ p ∈ T, p) ^ 2 ∣ x :=
    squared_product_dvd T (fun p hp => (hS p (hT hp)).1)
      (fun p hp => ((hmem p).mp (hT hp)).2.2)
  have hcop (T : Finset ℕ) (hT : T ⊆ S) : Coprime 6 (∏ p ∈ T, p) :=
    coprime_six_product T (fun p hp => hS p (hT hp))
  have hpos (T : Finset ℕ) (hT : T ⊆ S) : 0 < ∏ p ∈ T, p :=
    Finset.prod_pos (fun p hp => (hS p (hT hp)).1.pos)
  have h36prod (T : Finset ℕ) (hT : T ⊆ S) : 36 * (∏ p ∈ T, p) ^ 2 ∣ x :=
    ((hcop T hT).pow 2 2).mul_dvd_of_dvd_of_dvd h36 (hprod T hT)
  have six_closed (T : Finset ℕ) (hT : T ⊆ S) (hp : (6 * (∏ p ∈ T, p) + 1).Prime) :
      6 * (∏ p ∈ T, p) + 1 ∈ S := by
    let k := ∏ p ∈ T, p
    have hk : 0 < k := hpos T hT
    change (6 * k + 1).Prime at hp
    change 6 * k + 1 ∈ S
    have hd : (6 * k) * (6 * k) ∣ x := by
      rw [show (6 * k) * (6 * k) = 36 * k ^ 2 by ring]
      exact h36prod T hT
    exact (hmem _).mpr ⟨hp, by omega, force_if_unique hx hu
      (unit_factor hx hd hp (by omega) (fun _ _ h => h))⟩
  by_cases h27 : 27 ∣ x
  · have h4 : 4 ∣ x := dvd_trans (by decide : 4 ∣ 36) h36
    have h108 : 108 ∣ x := (by decide : Coprime 4 27).mul_dvd_of_dvd_of_dvd h4 h27
    have hs19 : 19 ∈ S := (hmem _).mpr ⟨by decide, by decide, force_if_unique hx hu
      (high_three (e := 6) hx h108 (by decide) (by decide) (by decide))⟩
    obtain ⟨T, hT, hforced⟩ := high S hS hs7 hs19 hs43
    let k := ∏ p ∈ T, p
    have hk : 0 < k := hpos T hT
    change ((6 * k + 1).Prime ∧ 6 * k + 1 ∉ S) ∨
      ((18 * k + 1).Prime ∧ 18 * k + 1 ∉ S) at hforced
    rcases hforced with ⟨hp, hnot⟩ | ⟨hp, hnot⟩
    · exact hnot (six_closed T hT hp)
    · have hc : Coprime 108 (k ^ 2) :=
        Nat.Coprime.coprime_dvd_left (by decide : 108 ∣ (6 : ℕ) ^ 3) ((hcop T hT).pow 3 2)
      have hd : (3 * (6 * k)) * (6 * k) ∣ x := by
        rw [show (3 * (6 * k)) * (6 * k) = 108 * k ^ 2 by ring]
        exact hc.mul_dvd_of_dvd_of_dvd h108 (hprod T hT)
      exact hnot ((hmem _).mpr ⟨hp, by omega, force_if_unique hx hu
        (high_three hx hd hp (by omega) ⟨2 * k, by ring⟩)⟩)
  · have hs13 : 13 ∈ S := (hmem _).mpr ⟨by decide, by decide, force_if_unique hx hu
      (low_three (e := 2) hx h6 h27 h36 (by decide) (by decide))⟩
    obtain ⟨T, hT, hforced⟩ := low S hS hs7 hs13 hs43
    let k := ∏ p ∈ T, p
    have hk : 0 < k := hpos T hT
    change ((6 * k + 1).Prime ∧ 6 * k + 1 ∉ S) ∨
      ((12 * k + 1).Prime ∧ 12 * k + 1 ∉ S) at hforced
    rcases hforced with ⟨hp, hnot⟩ | ⟨hp, hnot⟩
    · exact hnot (six_closed T hT hp)
    · have hd : 9 * (2 * k) ^ 2 ∣ x := by
        rw [show 9 * (2 * k) ^ 2 = 36 * k ^ 2 by ring]
        exact h36prod T hT
      exact hnot ((hmem _).mpr ⟨hp, by omega, force_if_unique hx hu
        (low_three hx h6 h27 hd hp (by omega))⟩)

end OMA.R_oeis_a085758_R2
