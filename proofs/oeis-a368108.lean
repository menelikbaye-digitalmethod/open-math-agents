import OMAStatements.S_oeis_a368108

/-!
# The greedy sequence A368108 is a permutation with increasing primes

Source: OEIS A368108, conjecture of David James Sycamore (December 2023).

A previously unseen prime first occurs alone or together with a single
previously seen prime. A prime cannot divide every sufficiently late term,
so the greedy rule eventually selects every multiple of each prime.

For prime order, track a prime p before the term p occurs. If p is available
then the next term is at most p. During a run of multiples of p, a fresh
prime between p and 2p bounds the greedy choice. This forces each such
multiple to be just p times the eligible prime and excludes a fallback.
-/

namespace A368

open OMA.S_oeis_a368108

noncomputable def s (n : ℕ) : ℕ := (tab n).getLastD 0

def seen (n p : ℕ) : Prop := ∃ t ∈ tab n, p ∣ t

lemma s_zero : s 0 = 3 := rfl

lemma s_succ (n : ℕ) : s (n+1) = OMA.S_oeis_a368108.next (tab n) := by
  simp [s, tab]

lemma s_mem (n : ℕ) : s n ∈ tab n := by
  cases n with
  | zero => decide
  | succ n => simp [s_succ, tab]

lemma tab_length (n : ℕ) : (tab n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma tab_subset {i j : ℕ} (h : i ≤ j) : tab i ⊆ tab j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact fun _ h => List.mem_append_left _ (ih h)

lemma lnm_spec {l : List ℕ} {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ l})
  refine ⟨p * (l.sum+1), by positivity, dvd_mul_right _ _, ?_⟩
  intro hm
  have h := List.le_sum_of_mem hm
  nlinarith [Nat.mul_le_mul_right (l.sum+1) hp]

lemma fallback_spec {x : ℕ} (hx : 0 < x) :
    let p := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
    p.Prime ∧ ¬p ∣ x := by
  apply Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ x})
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (x+1)
  exact ⟨p, hp, fun hd => (Nat.not_succ_le_self x) (h.trans (Nat.le_of_dvd hx hd))⟩

lemma next_good {l : List ℕ} (hl : 0 < l.getLastD 0) :
    0 < OMA.S_oeis_a368108.next l ∧ OMA.S_oeis_a368108.next l ∉ l := by
  unfold OMA.S_oeis_a368108.next
  split
  next h =>
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' h (lnm l)
    rw [he]
    have pp := (Finset.mem_filter.mp hp).2.1
    exact ⟨(lnm_spec pp.pos).1,(lnm_spec pp.pos).2.2⟩
  next _ =>
    have h := lnm_spec (l := l) (fallback_spec hl).1.pos
    exact ⟨h.1, h.2.2⟩

lemma tab_pos {n x : ℕ} (h : x ∈ tab n) : 0 < x := by
  induction n generalizing x with
  | zero => simp [tab] at h; omega
  | succ n ih =>
    change x ∈ tab n ++ [_] at h
    rcases List.mem_append.mp h with ho | hn
    · exact ih ho
    · simp only [List.mem_singleton] at hn
      exact hn ▸ (next_good (ih (s_mem n))).1

lemma s_novel (n : ℕ) : s (n+1) ∉ tab n := by
  rw [s_succ]
  exact (next_good (tab_pos (s_mem n))).2

lemma tab_nodup (n : ℕ) : (tab n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tab, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb he
    simp only [List.mem_singleton] at hb
    exact s_novel n (by simpa only [s_succ, ← hb, ← he] using ha)

lemma mem_missing {n p : ℕ} :
    p ∈ missing (tab n) (s n) ↔ p.Prime ∧ seen n p ∧ ¬p ∣ s n := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hp,hs,hn⟩
    obtain ⟨t,ht,hd⟩ := hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (Nat.le_of_dvd (tab_pos ht) hd).trans (List.le_sum_of_mem ht)
      omega),hp,⟨t,ht,hd⟩,hn⟩

lemma select_le {n p m : ℕ} (hp : p.Prime) (hs : seen n p) (hn : ¬p∣s n)
    (hm : 0 < m) (hd : p ∣ m) (hf : m ∉ tab n) : s (n+1) ≤ m := by
  have h := mem_missing.mpr ⟨hp,hs,hn⟩
  rw [s_succ]
  unfold OMA.S_oeis_a368108.next
  change (if h' : (missing (tab n) (s n)).Nonempty then _ else _) ≤ _
  rw [dif_pos ⟨p,h⟩]
  exact (Finset.inf'_le (lnm (tab n)) h).trans (Nat.sInf_le ⟨hm,hd,hf⟩)

lemma step_cases (n : ℕ) :
    (∃ p, p.Prime ∧ seen n p ∧ ¬p ∣ s n ∧ p ∣ s (n+1)) ∨
    ((∀ p, p.Prime → seen n p → p ∣ s n) ∧ (s (n+1)).Prime ∧ ¬seen n (s (n+1)) ∧
     ∀ p, p.Prime → ¬seen n p → s (n+1) ≤ p) := by
  classical
  by_cases h : (missing (tab n) (s n)).Nonempty
  · left
    obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_inf' h (lnm (tab n))
    obtain ⟨pp,hs,hn⟩ := mem_missing.mp hp
    refine ⟨p,pp,hs,hn,?_⟩
    rw [s_succ, OMA.S_oeis_a368108.next]
    change p ∣ (if h' : (missing (tab n) (s n)).Nonempty then _ else _)
    rw [dif_pos h]
    change p ∣ (missing (tab n) (s n)).inf' h (lnm (tab n))
    rw [he]
    exact (lnm_spec pp.pos).2.1
  · right
    have hall (p : ℕ) (hp : p.Prime) (hs : seen n p) : p ∣ s n := by
      by_contra hn
      exact h ⟨p,mem_missing.mpr ⟨hp,hs,hn⟩⟩
    let q := sInf {p : ℕ | p.Prime ∧ ¬p ∣ s n}
    have hq : q.Prime ∧ ¬q ∣ s n := fallback_spec (tab_pos (s_mem n))
    have hs : ¬seen n q := fun ha => hq.2 (hall q hq.1 ha)
    have hqnov : q ∉ tab n := fun hm => hs ⟨q,hm,dvd_refl _⟩
    have he : s (n+1) = q := by
      rw [s_succ, OMA.S_oeis_a368108.next]
      change (if h' : (missing (tab n) (s n)).Nonempty then _ else _) = q
      rw [dif_neg h]
      change lnm (tab n) q = q
      exact le_antisymm (Nat.sInf_le ⟨hq.1.pos,dvd_refl _,hqnov⟩)
        (Nat.le_of_dvd (lnm_spec hq.1.pos).1 (lnm_spec hq.1.pos).2.1)
    rw [he]
    refine ⟨hall,hq.1,hs,?_⟩
    intro p hp hseen
    exact Nat.sInf_le ⟨hp,fun hd => hseen ⟨s n,s_mem n,hd⟩⟩

lemma tab_prefix {i j : ℕ} (h : i ≤ j) : (tab i).IsPrefix (tab j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih => exact ih.trans ⟨_, rfl⟩

lemma a_eq_getElem {n i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n+3) :
    a i = (tab n)[i-1]'(by rw [tab_length]; omega) := by
  unfold a
  rw [List.getD_eq_getElem _ _ (by rw [tab_length]; omega)]
  rcases le_total i n with h | h
  · exact (tab_prefix h).getElem (by rw [tab_length]; omega)
  · exact ((tab_prefix h).getElem (by rw [tab_length]; omega)).symm

lemma mem_iff_a {n x : ℕ} : x ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i = x := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
    have hk' := hk
    rw [tab_length] at hk'
    refine ⟨k+1,by omega,by omega,?_⟩
    simpa [a_eq_getElem (n := n) (i := k+1) (by omega) (by omega)] using he
  · rintro ⟨i,hi,hn,rfl⟩
    rw [a_eq_getElem hi hn]
    exact List.getElem_mem _

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rw [a_eq_getElem (n := i+j) hi (by omega), a_eq_getElem (n := i+j) hj (by omega)] at h
  have := (tab_nodup (i+j)).getElem_inj_iff.mp h
  omega

lemma a_eq_s (n : ℕ) : a (n+3) = s n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [a_eq_getElem (n := n+1) (by omega) le_rfl, s_succ]
    simp only [tab]
    rw [List.getElem_append_right (by rw [tab_length]; omega)]
    simp [tab_length]

end A368

namespace A368.Surj

open OMA.S_oeis_a368108

lemma seen_mono {i j p : ℕ} (hij : i ≤ j) (hp : seen i p) : seen j p := by
  obtain ⟨t, ht, hpt⟩ := hp
  exact ⟨t, tab_subset hij ht, hpt⟩

lemma seen_le_sum {n p : ℕ} (h : seen n p) : p ≤ (tab n).sum := by
  obtain ⟨t, ht, hd⟩ := h
  exact (Nat.le_of_dvd (tab_pos ht) hd).trans (List.le_sum_of_mem ht)

lemma absent_forces {q m : ℕ} (hq : q.Prime) (seenq : ∃ n, seen n q)
    (hm : 0 < m) (hd : q ∣ m) (absent : ∀ n, m ∉ tab n) :
    ∃ N, ∀ n ≥ N, q ∣ s n := by
  have inj : Function.Injective s := by
    intro i j hij
    have := a_inj (i := i+3) (j := j+3) (by omega) (by omega)
      (by simpa only [a_eq_s] using hij)
    omega
  obtain ⟨L, hL⟩ := Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (m+1)
  obtain ⟨k, hk⟩ := seenq
  refine ⟨max k L, fun n hn => ?_⟩
  by_contra h
  have := select_le hq (seen_mono (by omega : k ≤ n) hk) h hm hd (absent n)
  have := hL (n+1) (by omega)
  omega

lemma uniform_up_to {P : ℕ → ℕ → Prop} (b : ℕ)
    (h : ∀ p ≤ b, ∃ K, ∀ n ≥ K, P p n) :
    ∃ K, ∀ n ≥ K, ∀ p ≤ b, P p n := by
  induction b with
  | zero =>
    obtain ⟨K, hK⟩ := h 0 (by omega)
    exact ⟨K, fun n hn p hp => by simpa only [show p = 0 by omega] using hK n hn⟩
  | succ b ih =>
    obtain ⟨K, hK⟩ := ih (fun p hp => h p (by omega))
    obtain ⟨L, hL⟩ := h (b+1) (by omega)
    refine ⟨max K L, fun n hn p hp => ?_⟩
    rcases Nat.eq_or_lt_of_le hp with rfl | hsmall
    · exact hL n (by omega)
    · exact hK n (by omega) p (by omega)

lemma unbounded_seen (b : ℕ) : ∃ r, b < r ∧ r.Prime ∧ ∃ n, seen n r := by
  classical
  by_contra h
  have bound {p : ℕ} (hp : p.Prime) (he : ∃ n, seen n p) : p ≤ b := by
    by_contra! hh
    exact h ⟨p, hh, hp, he⟩
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (b+1)
  obtain ⟨K, hK⟩ := uniform_up_to (P := fun p n =>
    p.Prime → (∃ j, seen j p) → seen n p ∧ p ∣ s n) b (by
      intro p _
      by_cases hp : p.Prime
      · by_cases he : ∃ j, seen j p
        · obtain ⟨N, hN⟩ := absent_forces hp he (Nat.mul_pos hp.pos hr.pos)
            (dvd_mul_right p r) (fun n hn => by
              have := bound hr ⟨n, p*r, hn, dvd_mul_left r p⟩
              omega)
          obtain ⟨j, hj⟩ := he
          exact ⟨max N j, fun n hh _ _ => ⟨seen_mono (by omega) hj, hN n (by omega)⟩⟩
        · exact ⟨0, fun _ _ _ H => (he H).elim⟩
      · exact ⟨0, fun _ _ H => (hp H).elim⟩)
  rcases step_cases K with ⟨q,hq,hseen,hnot,_⟩ | ⟨_,hprime,hnot,_⟩
  · exact hnot (hK K le_rfl q (bound hq ⟨K,hseen⟩) hq ⟨K,hseen⟩).2
  · have he : ∃ j, seen j (s (K+1)) := ⟨K+1, s (K+1), s_mem _, dvd_refl _⟩
    exact hnot (hK K le_rfl _ (bound hprime he) hprime he).1

lemma first_after {r t : ℕ} (habs : ¬ seen t r) (he : ∃ n, seen n r) :
    ∃ j, t ≤ j ∧ ¬ seen j r ∧ r ∣ s (j+1) := by
  classical
  let i := Nat.find he
  have hi : seen i r := Nat.find_spec he
  have ht : t < i := by
    by_contra! h
    exact habs (seen_mono h hi)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hprev : ¬ seen j r := Nat.find_min he (show j < i by omega)
  refine ⟨j, by omega, hprev, ?_⟩
  rw [hj] at hi
  obtain ⟨x, hx, hd⟩ := hi
  rw [tab, List.mem_append, List.mem_singleton, ← s_succ] at hx
  rcases hx with hx | rfl
  · exact (hprev ⟨x, hx, hd⟩).elim
  · exact hd

lemma new_regular {j h r : ℕ} (hh : h.Prime) (hr : r.Prime) (hs : seen j h)
    (hn : ¬ h ∣ s j) (hf : ¬ seen j r) (hdh : h ∣ s (j+1)) (hdr : r ∣ s (j+1)) :
    s (j+1) = h*r := by
  have cop : h.Coprime r := (Nat.coprime_primes hh hr).mpr (by rintro rfl; exact hf hs)
  have hlow := Nat.le_of_dvd (tab_pos (s_mem _)) (cop.mul_dvd_of_dvd_of_dvd hdh hdr)
  have hupp := select_le hh hs hn (Nat.mul_pos hh.pos hr.pos) (dvd_mul_right h r)
      (fun hm => hf ⟨h*r, hm, dvd_mul_left r h⟩)
  exact le_antisymm hupp hlow

lemma every_prime_seen {p : ℕ} (hp : p.Prime) : ∃ n, seen n p := by
  by_contra h
  obtain ⟨r, hrb, hr, he⟩ := unbounded_seen (p + (tab 0).sum)
  obtain ⟨j, _, hf, hdr⟩ := first_after (t := 0) (r := r)
    (fun hs => by have := seen_le_sum hs; omega) he
  rcases step_cases j with ⟨q, hq, hs, hn, hdq⟩ | ⟨_, hs, _, hmin⟩
  · have heq := new_regular hq hr hs hn hf hdq hdr
    have hle := select_le hq hs hn (Nat.mul_pos hq.pos hp.pos) (dvd_mul_right q p)
      (fun hm => h ⟨j, q*p, hm, dvd_mul_left p q⟩)
    rw [heq] at hle
    have hlt := Nat.mul_lt_mul_of_pos_left (show p < r by omega) hq.pos
    omega
  · have heq := (Nat.prime_dvd_prime_iff_eq hr hs).mp hdr
    have := hmin p hp (fun H => h ⟨j,H⟩)
    omega

lemma transfer_divisibility {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (persistent : ∀ n ≥ N, p ∣ s n) : ∃ K, ∀ n ≥ K, q ∣ s n := by
  by_cases heq : p = q
  · exact heq ▸ ⟨N, persistent⟩
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes ((tab N).sum+p+1)
  apply absent_forces hq (every_prime_seen hq) (Nat.mul_pos hq.pos hr.pos) (dvd_mul_right q r)
  intro n hm
  obtain ⟨i, hi, _, he⟩ := mem_iff_a.mp hm
  by_cases hl : i ≤ N + 3
  · have hm' : q*r ∈ tab N := mem_iff_a.mpr ⟨i,hi,hl,he⟩
    have := List.le_sum_of_mem hm'
    have := Nat.le_mul_of_pos_left r hq.pos
    omega
  · have hix : i = (i-3)+3 := by omega
    rw [hix, a_eq_s] at he
    have hd := persistent (i-3) (by omega)
    rw [he] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact heq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    · have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
      omega

lemma no_persistent {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ¬ (∀ n ≥ N, p ∣ s n) := by
  intro h
  obtain ⟨K, hK⟩ := transfer_divisibility hp Nat.prime_two h
  obtain ⟨L, hL⟩ := transfer_divisibility hp Nat.prime_three h
  let t := max K L
  obtain ⟨r, hrb, hr, he⟩ := unbounded_seen ((tab t).sum+3)
  obtain ⟨j, ht, hf, hdr⟩ := first_after (t := t) (r := r)
    (fun hs => by have := seen_le_sum hs; omega) he
  have h2 := hK (j+1) (by dsimp [t] at ht; omega)
  have h3 := hL (j+1) (by dsimp [t] at ht; omega)
  rcases step_cases j with ⟨q, hq, hs, hn, hdq⟩ | ⟨_, hs, _, _⟩
  · have heq := new_regular hq hr hs hn hf hdq hdr
    rw [heq] at h2 h3
    have neq2 : ¬ 2 ∣ r := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd
      omega
    have neq3 : ¬ 3 ∣ r := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      omega
    have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      ((Nat.prime_two.dvd_mul.mp h2).resolve_right neq2)
    have h3q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      ((Nat.prime_three.dvd_mul.mp h3).resolve_right neq3)
    omega
  · have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2
    have h3q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h3
    omega

lemma surjective_terms (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, by decide, rfl⟩
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨N,hN⟩ := absent_forces hp (every_prime_seen hp) hm hd (fun n H => by
    obtain ⟨i, hi, _, he⟩ := mem_iff_a.mp H
    exact h ⟨i, hi, he⟩)
  exact no_persistent hp N hN

end A368.Surj

open OMA.S_oeis_a368108

namespace A368

lemma order_tab_succ (n x : ℕ) : x ∈ tab (n+1) ↔ x ∈ tab n ∨ x = s (n+1) := by
  rw [s_succ, tab]
  simp

lemma order_seen_succ (n p : ℕ) : seen (n+1) p ↔ seen n p ∨ p ∣ s (n+1) := by
  constructor
  · rintro ⟨x,hx,hd⟩
    rcases (order_tab_succ n x).mp hx with hm | rfl
    · exact Or.inl ⟨x,hm,hd⟩
    · exact Or.inr hd
  · rintro (⟨x,hx,hd⟩ | hd)
    · exact ⟨x,tab_subset (Nat.le_succ n) hx,hd⟩
    · exact ⟨_,s_mem _,hd⟩

lemma order_seen_small (n : ℕ) : seen n 2 ∧ seen n 3 := by
  constructor
  · exact ⟨2, tab_subset (Nat.zero_le n) (by simp [tab]), dvd_rfl⟩
  · exact ⟨3, tab_subset (Nat.zero_le n) (by simp [tab]), dvd_rfl⟩

lemma order_prime_factor {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : r ∣ p*q) : r = p ∨ r = q := by
  exact (hr.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
    (Nat.prime_dvd_prime_iff_eq hr hq).mp

lemma order_mul_free {n r t : ℕ} (hn : ¬ seen n t) : r*t ∉ tab n := by
  intro hf
  exact hn ⟨_, hf, dvd_mul_left _ _⟩

lemma order_no_fallback {n p t : ℕ} (hp : p.Prime) (hl : 3 < p) (ht : t.Prime)
    (he : s n = p*t) (hall : ∀ q, q.Prime → seen n q → q ∣ s n) : False := by
  have h2 := hall 2 Nat.prime_two (order_seen_small n).1
  have h3 := hall 3 Nat.prime_three (order_seen_small n).2
  rw [he] at h2 h3
  rcases order_prime_factor hp ht Nat.prime_two h2 with h | h <;>
    rcases order_prime_factor hp ht Nat.prime_three h3 with e | e <;> omega

lemma order_bertrand {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    ∃ t, t.Prime ∧ p < t ∧ t < 2*p := by
  obtain ⟨t, ht, hlower, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  refine ⟨t, ht, hlower, lt_of_le_of_ne hupper ?_⟩
  intro he
  have ht2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp
    (show 2 ∣ t by rw [he]; exact dvd_mul_right _ _)
  omega

lemma order_semiprime {h p z : ℕ} (hh : h.Prime) (hp : p.Prime) (hne : h ≠ p)
    (hd : h ∣ z) (hpd : p ∣ z) (hz : 0 < z) (hsmall : z < 2 * (h*p)) : z = p*h := by
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes hh hp).mpr hne).mul_dvd_of_dvd_of_dvd hd hpd
  have hpos := Nat.mul_pos hh.pos hp.pos
  have hkpos : 0 < k := by by_contra! he; simp [show k = 0 by omega] at hk; omega
  have hklt : k < 2 := by
    by_contra! he
    have := Nat.mul_le_mul_left (h*p) he
    rw [← hk] at this
    omega
  rw [show k = 1 by omega, mul_one] at hk
  simpa [Nat.mul_comm] using hk

def OrderInv (p n : ℕ) : Prop :=
  (∀ q ∈ tab n, q.Prime → q ≤ p) ∧
  ((¬ seen n p ∨ p ∣ s n) → ∀ q, q.Prime → seen n q → q ≤ p) ∧
  (p ∣ s n → ∃ h, h.Prime ∧ s n = p*h)

lemma order_inv (p : ℕ) (hp : p.Prime) (hl : 3 < p) :
    ∀ n, p ∉ tab n → OrderInv p n := by
  intro n
  induction n with
  | zero =>
    intro _
    have hsmall (x : ℕ) (hm : x ∈ tab 0) : x ≤ 3 := by
      simp [tab] at hm
      omega
    refine ⟨fun x hx _ => (hsmall x hx).trans (by omega), ?_, ?_⟩
    · rintro _ q _ ⟨x,hx,hd⟩
      exact (Nat.le_of_dvd (tab_pos hx) hd).trans ((hsmall x hx).trans (by omega))
    · intro hd
      rw [s_zero] at hd
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      omega
  | succ n ih =>
    intro hnot
    have hn : p ∉ tab n := fun h => hnot (tab_subset (Nat.le_succ n) h)
    have hne : s (n+1) ≠ p := fun e => hnot (e ▸ s_mem (n+1))
    obtain ⟨h1,h2,h3⟩ := ih hn
    have hz := tab_pos (s_mem (n+1))
    have build (hprime : (s (n+1)).Prime → s (n+1) ≤ p)
        (hseen : (¬ seen (n+1) p ∨ p ∣ s (n+1)) →
          ∀ q, q.Prime → seen (n+1) q → q ≤ p)
        (hprod : p ∣ s (n+1) → ∃ h, h.Prime ∧ s (n+1) = p*h) : OrderInv p (n+1) := by
      refine ⟨?_,hseen,hprod⟩
      intro q hq hqp
      rcases (order_tab_succ n q).mp hq with h | rfl
      · exact h1 _ h hqp
      · exact hprime hqp
    by_cases hs : seen n p
    · have hsn : seen (n+1) p := (order_seen_succ n p).mpr (Or.inl hs)
      by_cases hd : p ∣ s n
      · have hbound := h2 (Or.inr hd)
        obtain ⟨t,ht,he⟩ := h3 hd
        rcases step_cases n with ⟨h, hh, hhs, hprev, hdiv⟩ | ⟨hall,_⟩
        · have hle := hbound h hh hhs
          have hdiff : h ≠ p := fun e => hprev (e ▸ hd)
          obtain ⟨r,hr,hrp,hr2⟩ := order_bertrand hp hl
          have hrnew : ¬ seen n r := fun hm => (not_le_of_gt hrp) (hbound r hr hm)
          have hnxt := select_le hh hhs hprev (Nat.mul_pos hh.pos hr.pos)
            (dvd_mul_right h r) (order_mul_free hrnew)
          have hsmall : s (n+1) < 2*(h*p) := by
            calc
              s (n+1) ≤ h*r := hnxt
              _ < h*(2*p) := Nat.mul_lt_mul_of_pos_left hr2 hh.pos
              _ = _ := by ring
          have prod (d : p ∣ s (n+1)) :=
            order_semiprime hh hp hdiff hdiv d hz hsmall
          refine build ?_ ?_ ?_
          · intro hpr
            have e := (Nat.prime_dvd_prime_iff_eq hh hpr).mp hdiv
            omega
          · rintro (hab | dp) q hq hqseen
            · exact (hab hsn).elim
            rcases (order_seen_succ n q).mp hqseen with ho | d
            · exact hbound q hq ho
            rw [prod dp] at d
            rcases order_prime_factor hp hh hq d with e | e <;> omega
          · exact fun dp => ⟨h,hh,prod dp⟩
        · exact (order_no_fallback hp hl ht he hall).elim
      · have hle := select_le hp hs hd hp.pos dvd_rfl hn
        have hlt : s (n+1) < p := lt_of_le_of_ne hle hne
        have hnd : ¬ p ∣ s (n+1) := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hz h)
        exact build (fun _ => hle) (fun h => (h.elim (· hsn) hnd).elim)
          (fun h => (hnd h).elim)
    · have hbound := h2 (Or.inl hs)
      rcases step_cases n with ⟨h,hh,hhs,hprev,hdiv⟩ | ⟨_,hpr,_,hmin⟩
      · have hnxt := select_le hh hhs hprev (Nat.mul_pos hh.pos hp.pos)
          (dvd_mul_right h p) (order_mul_free hs)
        have hle := hbound h hh hhs
        have hdiff : h ≠ p := fun e => hs (e ▸ hhs)
        refine build ?_ ?_ ?_
        · intro hpr
          have := (Nat.prime_dvd_prime_iff_eq hh hpr).mp hdiv
          omega
        · intro _ q hq hqs
          rcases (order_seen_succ n q).mp hqs with ho | hd
          · exact hbound q hq ho
          by_cases he : h = q
          · omega
          have hd2 := ((Nat.coprime_primes hh hq).mpr he).mul_dvd_of_dvd_of_dvd hdiv hd
          exact Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd hz hd2).trans hnxt) hh.pos
        · intro dp
          exact ⟨h,hh,order_semiprime hh hp hdiff hdiv dp hz (by have := Nat.mul_pos hh.pos hp.pos; omega)⟩
      · have hle := hmin p hp hs
        have hnd : ¬ p ∣ s (n+1) := fun d => hne ((Nat.prime_dvd_prime_iff_eq hp hpr).mp d).symm
        apply build (fun _ => hle) _ (fun h => (hnd h).elim)
        intro _ q hq hqs
        rcases (order_seen_succ n q).mp hqs with ho | d
        · exact hbound q hq ho
        · exact (Nat.le_of_dvd hz d).trans hle

theorem prime_order {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hp : (a i).Prime) (hq : (a j).Prime) (hlt : a i < a j) : i < j := by
  have a1 : a 1 = 1 := a_eq_getElem (n := 0) (by decide) (by decide)
  have a2 : a 2 = 2 := a_eq_getElem (n := 0) (by decide) (by decide)
  have a3 : a 3 = 3 := a_eq_getElem (n := 0) (by decide) (by decide)
  have hj3 : 3 ≤ j := by
    by_contra! h
    have e : j = 1 ∨ j = 2 := by omega
    rcases e with rfl | rfl
    · rw [a1] at hq
      exact Nat.not_prime_one hq
    · rw [a2] at hlt
      exact (not_lt_of_ge hp.two_le) hlt
  by_cases hl : 3 < a i
  · let n := j - 3
    have hlen : n+3 = j := by dsimp [n]; omega
    have hm : a j ∈ tab n := mem_iff_a.mpr ⟨j,hj,hlen.ge,rfl⟩
    have hpm : a i ∈ tab n := by
      by_contra h
      exact (not_le_of_gt hlt) ((order_inv (a i) hp hl n h).1 (a j) hm hq)
    obtain ⟨k,hk,hkj,he⟩ := mem_iff_a.mp hpm
    have ke := a_inj hk hi he
    exact lt_of_le_of_ne (ke ▸ (hlen ▸ hkj)) (fun e => (ne_of_lt hlt) (congrArg a e))
  · have e : a i = 2 ∨ a i = 3 := by have := hp.two_le; omega
    rcases e with e | e
    · have he := a_inj hi (by decide : 1 ≤ 2) (e.trans a2.symm)
      omega
    · have he := a_inj hi (by decide : 1 ≤ 3) (e.trans a3.symm)
      have hij : i ≠ j := fun h => (ne_of_lt hlt) (congrArg a h)
      omega

end A368

theorem OMA.solution : type_of% @OMA.S_oeis_a368108.main := by
  exact ⟨fun _ _ hi hj h => A368.a_inj hi hj h, A368.Surj.surjective_terms,
    fun _ _ hi hj hp hq h => A368.prime_order hi hj hp hq h⟩
