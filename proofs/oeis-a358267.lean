import OMAStatements.S_oeis_a358267

/-!
A proof of the permutation conjecture for A358267.
The free-step strategy is inspired by N. J. A. Sloane's proof for the
related but distinct greedy sequence https://oeis.org/A280866.
-/

namespace A358267Proof
open OMA.S_oeis_a358267

lemma candidate (L : List ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ m, 0 < m ∧ k ∣ m ∧ m ∉ L := by
  refine ⟨k * (L.sum + 1), by positivity, dvd_mul_right _ _, ?_⟩
  intro hm
  have hle : k * (L.sum + 1) ≤ L.sum := List.single_le_sum (by simp) _ hm
  have hbound := Nat.mul_le_mul_right (L.sum + 1) hk
  nlinarith

lemma lm_spec (L : List ℕ) (k : ℕ) (hk : 0 < k) :
    0 < lm L k ∧ k ∣ lm L k ∧ lm L k ∉ L := by
  exact Nat.sInf_mem (candidate L k hk)

lemma lm_le (L : List ℕ) (k m : ℕ) (hpos : 0 < m) (hdiv : k ∣ m)
    (hnew : m ∉ L) : lm L k ≤ m :=
  Nat.sInf_le ⟨hpos, hdiv, hnew⟩

lemma unused_spec (L : List ℕ) : 0 < unused L ∧ unused L ∉ L := by
  unfold unused
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L}) (by
    obtain ⟨m, hm, _, hn⟩ := candidate L 1 (by decide)
    exact ⟨m, hm, hn⟩)

lemma unused_le (L : List ℕ) (m : ℕ) (hpos : 0 < m) (hnew : m ∉ L) :
    unused L ≤ m := Nat.sInf_le ⟨hpos, hnew⟩

lemma radical_pos (x : ℕ) : 0 < ∏ p ∈ x.primeFactors, p := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma next_spec (x y : ℕ) (t : List ℕ) :
    0 < next (x :: y :: t) ∧ next (x :: y :: t) ∉ x :: y :: t := by
  classical
  simp only [next]
  split
  · exact ⟨(lm_spec _ _ (radical_pos x)).1, (lm_spec _ _ (radical_pos x)).2.2⟩
  · split
    · exact unused_spec _
    · rename_i hnonempty
      have hs : ((fun p => lm (x :: y :: t) p) ''
          ((x.primeFactors.filter fun p => ¬p ∣ y) : Set ℕ)).Nonempty := by
        have h : (x.primeFactors.filter fun p => ¬p ∣ y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hnonempty
        obtain ⟨p, hp⟩ := h
        exact ⟨_, p, hp, rfl⟩
      obtain ⟨p, hp, heq⟩ := Nat.sInf_mem hs
      have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [← heq]
      exact ⟨(lm_spec _ _ hpprime.pos).1, (lm_spec _ _ hpprime.pos).2.2⟩

lemma hist_shape (n : ℕ) : ∃ x y t, hist n = x :: y :: t := by
  induction n with
  | zero => exact ⟨2, 1, [], rfl⟩
  | succ n ih =>
    obtain ⟨x, y, t, h⟩ := ih
    exact ⟨next (hist n), x, y :: t, by simp [hist, h]⟩

lemma hist_length (n : ℕ) : (hist n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist, ih]

lemma hist_nodup (n : ℕ) : (hist n).Nodup := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    have hn : next (hist n) ∉ hist n := by
      obtain ⟨x, y, t, h⟩ := hist_shape n
      rw [h]
      exact (next_spec x y t).2
    simpa [hist] using And.intro hn ih

lemma hist_positive (n : ℕ) : ∀ x ∈ hist n, 0 < x := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    have hn : 0 < next (hist n) := by
      obtain ⟨x, y, t, h⟩ := hist_shape n
      rw [h]
      exact (next_spec x y t).1
    simpa [hist] using And.intro hn ih

lemma hist_unbounded (B : ℕ) : ∃ n x, x ∈ hist n ∧ B < x := by
  by_contra h
  push_neg at h
  have hs : (hist (B + 1)).toFinset ⊆ Finset.range (B + 1) := by
    intro x hx
    simp only [List.mem_toFinset, Finset.mem_range] at *
    have := h (B + 1) x hx
    omega
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (hist_nodup _), hist_length, Finset.card_range] at hc
  omega

lemma next_bound (x y q : ℕ) (t : List ℕ) (P : Finset ℕ)
    (hq : Nat.Prime q) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : x.primeFactors ⊆ P)
    (hfresh : ∀ z ∈ x :: y :: t, ¬ q ∣ z) :
    next (x :: y :: t) ≤ q * ∏ p ∈ P, p := by
  classical
  let R := ∏ p ∈ P, p
  have hR : 0 < R := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hqR : q * R ∉ x :: y :: t := by
    intro h
    exact hfresh _ h (dvd_mul_right _ _)
  have hrad_le : (∏ p ∈ x.primeFactors, p) ≤ R := by
    apply Nat.le_of_dvd hR
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  simp only [next]
  split
  · have hnew : q * (∏ p ∈ x.primeFactors, p) ∉ x :: y :: t := by
      intro h
      exact hfresh _ h (dvd_mul_right _ _)
    calc
      lm _ _ ≤ q * (∏ p ∈ x.primeFactors, p) :=
        lm_le _ _ _ (Nat.mul_pos hq.pos (radical_pos x)) (dvd_mul_left _ _) hnew
      _ ≤ q * R := Nat.mul_le_mul_left _ hrad_le
  · split
    · exact unused_le _ _ (Nat.mul_pos hq.pos hR) hqR
    · rename_i hne
      have hn : (x.primeFactors.filter fun p => ¬p ∣ y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨p, hp⟩ := hn
      have hpP : p ∈ P := hsub (Finset.mem_filter.mp hp).1
      have hpdvd : p ∣ R := Finset.dvd_prod_of_mem id hpP
      have hple : p ≤ R := Nat.le_of_dvd hR hpdvd
      have hpprime := hP p hpP
      have hnew : q * p ∉ x :: y :: t := by
        intro h
        exact hfresh _ h (dvd_mul_right _ _)
      calc
        sInf ((fun p => lm (x :: y :: t) p) ''
            ((x.primeFactors.filter fun p => ¬p ∣ y) : Set ℕ))
            ≤ lm (x :: y :: t) p := Nat.sInf_le ⟨p, hp, rfl⟩
        _ ≤ q * p := lm_le _ _ _ (Nat.mul_pos hq.pos hpprime.pos) (dvd_mul_left _ _) hnew
        _ ≤ q * R := Nat.mul_le_mul_left _ hple

lemma infinitely_many_prime_factors (P : Finset ℕ) :
    ∃ n x p, x ∈ hist n ∧ p ∈ x.primeFactors ∧ p ∉ P := by
  classical
  by_contra h
  push_neg at h
  let P' := P.filter Nat.Prime
  have hs : ∀ n x, x ∈ hist n → x.primeFactors ⊆ P' := by
    intro n x hx p hp
    exact Finset.mem_filter.mpr ⟨h n x p hx hp, Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨q, hqbound, hqprime⟩ := Nat.exists_infinite_primes (P'.sup id + 1)
  have hqnot : q ∉ P' := by
    intro hq
    have hle : q ≤ P'.sup id := Finset.le_sup (f := id) hq
    omega
  have hfresh : ∀ n z, z ∈ hist n → ¬q ∣ z := by
    intro n z hz hdiv
    have hp : q ∈ z.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hqprime, hdiv, Nat.ne_of_gt (hist_positive n z hz)⟩
    exact hqnot (hs n z hz hp)
  let B := max 2 (q * ∏ p ∈ P', p)
  have hall : ∀ n z, z ∈ hist n → z ≤ B := by
    intro n
    induction n with
    | zero => intro z hz; simp [hist] at hz; rcases hz with rfl | rfl <;> simp [B]
    | succ n ih =>
      obtain ⟨x, y, t, hshape⟩ := hist_shape n
      have hx : x ∈ hist n := by rw [hshape]; simp
      have hnew : next (hist n) ≤ B := by
        rw [hshape]
        have hbound := next_bound x y q t P' hqprime
          (fun p hp => (Finset.mem_filter.mp hp).2) (hs n x hx) (by simpa [hshape] using hfresh n)
        exact le_trans hbound (le_max_right _ _)
      intro z hz
      simp only [hist, List.mem_cons] at hz
      exact hz.elim (fun he => he ▸ hnew) (ih z)
  obtain ⟨n, x, hx, hxgt⟩ := hist_unbounded B
  exact (not_le_of_gt hxgt) (hall n x hx)

lemma lm_at_first_prime (L : List ℕ) (p k : ℕ)
    (hp : Nat.Prime p) (hk : 0 < k) (hcop : Nat.Coprime p k)
    (hfresh : ∀ z ∈ L, ¬p ∣ z) (hdiv : p ∣ lm L k) :
    lm L k = p * k := by
  have hnew : p * k ∉ L := by
    intro hz
    exact hfresh _ hz (dvd_mul_right _ _)
  have hupper : lm L k ≤ p * k :=
    lm_le _ _ _ (Nat.mul_pos hp.pos hk) (dvd_mul_left _ _) hnew
  have hlower : p * k ≤ lm L k := by
    apply Nat.le_of_dvd (lm_spec L k hk).1
    exact hcop.mul_dvd_of_dvd_of_dvd hdiv (lm_spec L k hk).2.1
  omega

lemma lm_self (L : List ℕ) (p : ℕ) (hp : 0 < p) (hnew : p ∉ L) :
    lm L p = p := by
  have hle := lm_le L p p hp (dvd_refl p) hnew
  have hge := Nat.le_of_dvd (lm_spec L p hp).1 (lm_spec L p hp).2.1
  omega

lemma next_single_new_prime (x y p : ℕ) (t : List ℕ) (hp : 0 < p)
    (hQ : x.primeFactors.filter (fun q => ¬q ∣ y) = {p})
    (hne : x.primeFactors ≠ {p}) (hnew : p ∉ x :: y :: t) :
    next (x :: y :: t) = p := by
  classical
  simp [next, hQ, Ne.symm hne, lm_self _ _ hp hnew]

lemma next_after_prime_is_free (p x : ℕ) (t : List ℕ) (hp : Nat.Prime p)
    (hdiv : p ∣ x) : next (p :: x :: t) = unused (p :: x :: t) := by
  classical
  simp [next, hp.primeFactors, hdiv, hp.ne_zero]

lemma next_after_new_product (p k x y : ℕ) (t : List ℕ)
    (hp : Nat.Prime p) (hk : 1 < k) (hkx : k ∣ x)
    (hfresh : ∀ z ∈ x :: y :: t, ¬p ∣ z) :
    next ((p * k) :: x :: y :: t) = p := by
  classical
  have hpx : ¬p ∣ x := hfresh x (by simp)
  have hk0 : k ≠ 0 := by omega
  have hpk : ¬p ∣ k := fun h => hpx (dvd_trans h hkx)
  have hQ : (p*k).primeFactors.filter (fun r => ¬r ∣ x) = {p} := by
    ext r
    simp only [Finset.mem_filter, Nat.primeFactors_mul hp.ne_zero hk0,
      hp.primeFactors, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hr | hr, hnot⟩
      · exact hr
      · exact False.elim (hnot (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hkx))
    · intro hr
      subst r
      exact ⟨Or.inl rfl, hpx⟩
  have hne : (p*k).primeFactors ≠ {p} := by
    obtain ⟨r, hr⟩ := (Nat.nonempty_primeFactors.mpr hk)
    have hrx : r ∣ x := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hkx
    have hrp : r ≠ p := by
      intro he
      subst r
      exact hpx hrx
    intro he
    have hrprod : r ∈ (p*k).primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hk0]
      exact Finset.mem_union.mpr (Or.inr hr)
    rw [he] at hrprod
    exact hrp (Finset.mem_singleton.mp hrprod)
  have hnew : p ∉ (p*k) :: x :: y :: t := by
    intro h
    simp only [List.mem_cons] at h
    rcases h with he | h
    · have := hp.pos
      nlinarith
    · exact hfresh p (by simpa only [List.mem_cons] using h) (dvd_refl p)
  exact next_single_new_prime (p*k) x p (y::t) hp.pos hQ hne hnew

lemma hist_subset {n m : ℕ} (h : n ≤ m) : hist n ⊆ hist m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact List.Subset.refl _
  | succ m ih =>
    by_cases he : n = m + 1
    · subst n; exact List.Subset.refl _
    · have hn : n ≤ m := by omega
      intro x hx
      exact List.mem_cons_of_mem _ (ih hn hx)

lemma hist_one_tail (n : ℕ) : ∃ x t, hist n = x :: t ∧ 1 ∈ t := by
  induction n with
  | zero => exact ⟨2, [1], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨x, t, h, hone⟩ := ih
    refine ⟨next (hist n), hist n, rfl, ?_⟩
    rw [h]
    exact List.mem_cons_of_mem _ hone

lemma hist_head_gt_one (n x : ℕ) (t : List ℕ) (heq : hist n = x :: t) : 1 < x := by
  have hpos := hist_positive n x (by rw [heq]; simp)
  have hnod := hist_nodup n
  rw [heq, List.nodup_cons] at hnod
  obtain ⟨z, u, hz, hone⟩ := hist_one_tail n
  rw [heq] at hz
  cases hz
  have hne : x ≠ 1 := by
    intro h
    subst x
    exact hnod.1 hone
  omega

lemma new_prime_triggers_free (x y p : ℕ) (t : List ℕ) (hx : 1 < x)
    (hp : Nat.Prime p) (hfresh : ∀ z ∈ x :: y :: t, ¬p ∣ z)
    (hdiv : p ∣ next (x :: y :: t)) :
    next (x :: y :: t) = unused (x :: y :: t) ∨
      next (next (x :: y :: t) :: x :: y :: t) = p ∧
      next (p :: next (x :: y :: t) :: x :: y :: t) =
        unused (p :: next (x :: y :: t) :: x :: y :: t) := by
  classical
  let L := x :: y :: t
  let Q := x.primeFactors.filter (fun r => ¬r ∣ y)
  have hpx : ¬p ∣ x := hfresh x (by simp)
  by_cases hfull : Q = x.primeFactors
  · let k := ∏ r ∈ x.primeFactors, r
    have hkx : k ∣ x := Nat.prod_primeFactors_dvd x
    have hkpos : 0 < k := radical_pos x
    have hk : 1 < k := by
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hx
      have hrd : r ∣ k := Finset.dvd_prod_of_mem id hr
      have hrle : r ≤ k := Nat.le_of_dvd hkpos hrd
      have hrprime := Nat.prime_of_mem_primeFactors hr
      have := hrprime.two_le
      omega
    have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr (fun h => hpx (dvd_trans h hkx))
    have hn : next L = lm L k := by
      change (if Q = x.primeFactors then lm L k else
        if Q = ∅ then unused L else sInf ((fun r => lm L r) '' (Q : Set ℕ))) = lm L k
      rw [if_pos hfull]
    have heq : next L = p*k := by
      rw [hn] at hdiv ⊢
      exact lm_at_first_prime L p k hp hkpos hcop hfresh hdiv
    right
    constructor
    · change next (next L :: x :: y :: t) = p
      rw [heq]
      exact next_after_new_product p k x y t hp hk hkx hfresh
    · change next (p :: next L :: x :: y :: t) = unused _
      exact next_after_prime_is_free p (next L) (x::y::t) hp hdiv
  · by_cases hempty : Q = ∅
    · left
      change (if Q = x.primeFactors then lm L (∏ r ∈ x.primeFactors, r) else
        if Q = ∅ then unused L else sInf ((fun r => lm L r) '' (Q : Set ℕ))) = unused L
      rw [if_neg hfull, if_pos hempty]
    · have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hs : ((fun r => lm L r) '' (Q : Set ℕ)).Nonempty := by
        obtain ⟨r, hr⟩ := hne
        exact ⟨_, r, hr, rfl⟩
      have hn : next L = sInf ((fun r => lm L r) '' (Q : Set ℕ)) := by
        change (if Q = x.primeFactors then lm L (∏ r ∈ x.primeFactors, r) else
          if Q = ∅ then unused L else sInf ((fun r => lm L r) '' (Q : Set ℕ))) = _
        rw [if_neg hfull, if_neg hempty]
      obtain ⟨r, hr, hreq⟩ := Nat.sInf_mem hs
      have hrx : r ∈ x.primeFactors := (Finset.mem_filter.mp hr).1
      have hrprime := Nat.prime_of_mem_primeFactors hrx
      have hrdvd : r ∣ x := Nat.dvd_of_mem_primeFactors hrx
      have hpr : p ≠ r := by
        intro he
        subst r
        exact hpx hrdvd
      have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hrprime).mpr hpr
      have heq : next L = p*r := by
        have hn' : next L = lm L r := hn.trans hreq.symm
        rw [hn'] at hdiv ⊢
        exact lm_at_first_prime L p r hp hrprime.pos hcop hfresh hdiv
      right
      constructor
      · change next (next L :: x :: y :: t) = p
        rw [heq]
        exact next_after_new_product p r x y t hp hrprime.one_lt hrdvd hfresh
      · change next (p :: next L :: x :: y :: t) = unused _
        exact next_after_prime_is_free p (next L) (x::y::t) hp hdiv

lemma free_steps_unbounded (N : ℕ) : ∃ n ≥ N, next (hist n) = unused (hist n) := by
  classical
  by_contra h
  push_neg at h
  let P := (hist N).toFinset.biUnion (fun z => z.primeFactors)
  obtain ⟨n, x, p, hxn, hpx, hpP⟩ := infinitely_many_prime_factors P
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpx
  have hp_not : ∀ z ∈ hist N, ¬p ∣ z := by
    intro z hz hd
    apply hpP
    apply Finset.mem_biUnion.mpr
    exact ⟨z, List.mem_toFinset.mpr hz,
      Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt (hist_positive N z hz)⟩⟩
  have hn : N ≤ n := by
    by_contra hnn
    have hxN : x ∈ hist N := hist_subset (by omega : n ≤ N) hxn
    exact hp_not x hxN (Nat.dvd_of_mem_primeFactors hpx)
  have hpreserve : ∀ j, N ≤ j → ∀ z ∈ hist j, ¬p ∣ z := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hp_not
    | succ j hj ih =>
      intro z hz
      simp only [hist, List.mem_cons] at hz
      rcases hz with he | hz
      · subst z
        intro hd
        obtain ⟨a, b, t, heq⟩ := hist_shape j
        have ha : 1 < a := hist_head_gt_one j a (b::t) heq
        have htrigger := new_prime_triggers_free a b p t ha hp (by simpa [heq] using ih)
          (by simpa [heq] using hd)
        rcases htrigger with hnow | ⟨hone, htwo⟩
        · apply h j hj
          simpa [heq] using hnow
        · have hfuture : next (hist (j+2)) = unused (hist (j+2)) := by
            simp only [hist]
            rw [heq]
            rw [hone]
            exact htwo
          exact h (j+2) (by omega) hfuture
      · exact ih z hz
  exact hpreserve n hn x hxn (Nat.dvd_of_mem_primeFactors hpx)

lemma next_injective : Function.Injective (fun n => next (hist n)) := by
  intro n m he
  change next (hist n) = next (hist m) at he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : next (hist n) ∈ hist m :=
      hist_subset (by omega : n + 1 ≤ m) (by simp [hist])
    obtain ⟨x, y, t, hh⟩ := hist_shape m
    have hn : next (hist m) ∉ hist m := by rw [hh]; exact (next_spec x y t).2
    exact hn (he ▸ hm)
  · have hn : next (hist m) ∈ hist n :=
      hist_subset (by omega : m + 1 ≤ n) (by simp [hist])
    obtain ⟨x, y, t, hh⟩ := hist_shape n
    have hm : next (hist n) ∉ hist n := by rw [hh]; exact (next_spec x y t).2
    exact hm (he.symm ▸ hn)

lemma every_positive_in_history
    (hfree : ∀ N, ∃ n ≥ N, next (hist n) = unused (hist n))
    (m : ℕ) (hm : 0 < m) : ∃ n, m ∈ hist n := by
  classical
  let S : Set ℕ := {n | next (hist n) = unused (hist n)}
  have hS : S.Infinite := Set.infinite_of_forall_exists_gt (by
    intro N
    obtain ⟨n, hn, he⟩ := hfree (N+1)
    exact ⟨n, he, by omega⟩)
  have hI : ((fun n => next (hist n)) '' S).Infinite := hS.image next_injective.injOn
  obtain ⟨z, ⟨n, hn, rfl⟩, hlarge⟩ := hI.exists_gt m
  change m < next (hist n) at hlarge
  by_contra h
  push_neg at h
  have hle : unused (hist n) ≤ m := unused_le _ _ hm (h n)
  change next (hist n) = unused (hist n) at hn
  rw [← hn] at hle
  omega

lemma hist_reverse_prefix {n m : ℕ} (h : n ≤ m) :
    ∃ t, (hist m).reverse = (hist n).reverse ++ t := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m hm ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [next (hist m)], by simp [hist, ht, List.append_assoc]⟩

lemma a_eq_history {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    a n = ((hist m).reverse).getD (n-1) 0 := by
  obtain ⟨t, ht⟩ := hist_reverse_prefix hnm
  rw [ht, List.getD_append]
  · rfl
  · simp only [List.length_reverse, hist_length]
    omega

lemma sequence_injective_positive {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (he : a n = a m) : n = m := by
  let j := max n m
  have hnJ : n ≤ j := le_max_left _ _
  have hmJ : m ≤ j := le_max_right _ _
  have h1 : n - 1 < (hist j).reverse.length := by simp [hist_length]; omega
  have h2 : m - 1 < (hist j).reverse.length := by simp [hist_length]; omega
  rw [a_eq_history hn hnJ, a_eq_history hm hmJ,
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at he
  have hh : (hist j).reverse.Nodup := List.nodup_reverse.mpr (hist_nodup j)
  have hi := (List.Nodup.getElem_inj_iff hh).mp he
  omega

lemma history_element_in_sequence (m z : ℕ) (hz : z ∈ hist m) :
    ∃ n, 1 ≤ n ∧ a n = z := by
  have hz' : z ∈ (hist m).reverse := by simpa using hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz'
  let n := i + 1
  have hn : n ≤ m + 2 := by
    simp only [List.length_reverse, hist_length] at hi
    dsimp [n]; omega
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  rw [a_eq_history (by dsimp [n]; omega) hn]
  obtain ⟨t, ht⟩ := hist_reverse_prefix (show m ≤ m+2 by omega)
  rw [ht]
  dsimp [n]
  rw [List.getD_append _ _ _ _ hi]
  rw [List.getD_eq_getElem _ _ hi]
  simpa [n] using he


end A358267Proof

open OMA.S_oeis_a358267 A358267Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358267.main := by
  intro m hm
  obtain ⟨j, hj⟩ := every_positive_in_history free_steps_unbounded m hm
  obtain ⟨n, hn, he⟩ := history_element_in_sequence j m hj
  refine ⟨n, ⟨hn, he⟩, ?_⟩
  intro k hk
  exact sequence_injective_positive hk.1 hn (hk.2.trans he.symm)


