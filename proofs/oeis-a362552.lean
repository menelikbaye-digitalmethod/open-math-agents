import OMAStatements.S_oeis_a362552

namespace OMA.S_oeis_a362552

private def hit (x y : ℕ) : Prop :=
  ∃ p, p ∈ x.primeFactors ∧ p ∈ y.primeFactors

private theorem hit_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    hit x y ↔ 1 < Nat.gcd x y := by
  constructor
  · rintro ⟨p, hp, hq⟩
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx)
        (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)))
  · intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd x y ≠ 1 by omega)
    exact ⟨p, hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_left _ _)) hx.ne',
      hp.mem_primeFactors (hd.trans (Nat.gcd_dvd_right _ _)) hy.ne'⟩

private theorem length_pre (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private theorem mem_pre {x n : ℕ} : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton, ih, show next (pre n) = a n from rfl]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

private def eligible (n m : ℕ) : Prop :=
  0 < m ∧ m ∉ pre (n + 2) ∧ m.primeFactors ≠ (a (n + 1)).primeFactors ∧
    (hit m (a (n + 1)) ↔ ¬ hit m (a n))

private theorem next_eq (n : ℕ) (h₀ : 0 < a n) (h₁ : 0 < a (n+1)) :
    a (n+2) = sInf {m | eligible n m} := by
  rw [a, next, length_pre, if_neg (by omega)]
  congr 1
  ext m
  have hl (k : ℕ) : (pre (k+1)).getLastD 0 = a k := by simp [pre, a]
  have hd : (pre (n+2)).dropLast = pre (n+1) := by simp [pre]
  simp only [Set.mem_ofPred_eq, eligible, hl, hd]
  by_cases hm : 0 < m
  · rw [hit_iff hm h₀, hit_iff hm h₁]
  · simp [hm]

private theorem one_side {x y : ℕ} (h : x.primeFactors ≠ y.primeFactors) :
    ∃ p, p.Prime ∧ (p ∈ x.primeFactors ↔ p ∉ y.primeFactors) := by
  classical
  by_contra! hn
  apply h
  ext p
  by_cases hp : p.Prime
  · specialize hn p hp
    tauto
  · simp [Nat.mem_primeFactors, hp]

private theorem exists_eligible {n : ℕ} (hd : (a (n+1)).primeFactors ≠ (a n).primeFactors) :
    ∃ m, eligible n m := by
  obtain ⟨p, hp, hpbit⟩ := one_side hd
  let B := (pre (n+2)).sum + 1
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes B
  have big {x : ℕ} (hx : x ∈ pre (n+2)) : x < q :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (List.le_sum_of_mem hx)) hqB
  have qa : q ∉ (a n).primeFactors := fun h =>
    (not_le_of_gt (big (mem_pre.mpr ⟨n, by omega, rfl⟩))) (Nat.le_of_mem_primeFactors h)
  have qb : q ∉ (a (n+1)).primeFactors := fun h =>
    (not_le_of_gt (big (mem_pre.mpr ⟨n+1, by omega, rfl⟩))) (Nat.le_of_mem_primeFactors h)
  have hs : (p*q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero]
    simp [hp, hq]
  refine ⟨p*q, Nat.mul_pos hp.pos hq.pos, ?_, ?_, ?_⟩
  · intro h
    exact (not_le_of_gt (big h)) (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_left q p))
  · rw [hs]
    exact fun h => qb (h ▸ (by simp : q ∈ ({p,q} : Finset ℕ)))
  · simpa only [hit, hs, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, qa, qb, or_false] using hpbit

private theorem a_zero : a 0 = 1 := by simp [a, pre, next]
private theorem a_one : a 1 = 2 := by simp [a, pre, next]

private theorem consecutive (n : ℕ) :
    0 < a n ∧ 0 < a (n+1) ∧ (a (n+1)).primeFactors ≠ (a n).primeFactors := by
  induction n with
  | zero => simp [a_zero, a_one, Nat.prime_two]
  | succ n ih =>
    have he := exists_eligible ih.2.2
    have hh : eligible n (a (n+2)) := by
      rw [next_eq n ih.1 ih.2.1]
      exact csInf_mem he
    exact ⟨ih.2.1, hh.1, hh.2.2.1⟩

private theorem chosen (n : ℕ) : eligible n (a (n+2)) := by
  have h := consecutive n
  rw [next_eq n h.1 h.2.1]
  exact csInf_mem (exists_eligible h.2.2)

private theorem greedy {n m : ℕ} (h : eligible n m) : a (n+2) ≤ m := by
  rw [next_eq n (consecutive n).1 (consecutive n).2.1]
  exact csInf_le' (show m ∈ {m | eligible n m} from h)

private theorem injective_a : Function.Injective a := by
  have distinct (i j : ℕ) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have hi : i = 0 := by omega
        simp [hi, a_zero, a_one]
      | succ j =>
        intro he
        exact (chosen j).2.1 (mem_pre.mpr ⟨i, h, he⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (distinct i j hij h).elim
  · exact hij
  · exact (distinct j i hij h.symm).elim

private theorem grows (m : ℕ) : ∃ N, ∀ n ≥ N, m < a n := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic m).preimage injective_a.injOn).bddAbove
  refine ⟨B+1, fun n hn => ?_⟩
  by_contra! h
  have := hB (show n ∈ a ⁻¹' Set.Iic m from h)
  omega

private def eventually (P : ℕ → Prop) : Prop := ∃ N, ∀ n ≥ N, P n

-- A missing number cannot lose its overlap after the sequence has grown past it.
private theorem settles {m : ℕ} (hm : 0 < m) (missing : ∀ n, a n ≠ m) :
    eventually (fun n => hit m (a n)) ∨ eventually (fun n => ¬ hit m (a n)) := by
  classical
  obtain ⟨N, hN⟩ := grows m
  have step (n : ℕ) (hn : N ≤ n) (h : hit m (a n)) : hit m (a (n+1)) := by
    by_contra hnHit
    have hdiff : m.primeFactors ≠ (a (n+1)).primeFactors := by
      obtain ⟨p, hp, _⟩ := h
      exact fun he => hnHit ⟨p, hp, he ▸ hp⟩
    have he : eligible n m :=
      ⟨hm, fun h => by obtain ⟨i, _, hi⟩ := mem_pre.mp h; exact missing i hi,
        hdiff, by simp [h, hnHit]⟩
    exact (not_le_of_gt (hN (n+2) (by omega))) (greedy he)
  by_cases hex : ∃ n ≥ N, hit m (a n)
  · obtain ⟨n, hn, hh⟩ := hex
    refine Or.inl ⟨n, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hh
    | succ k hk ih => exact step k (hn.trans hk) ih
  · exact Or.inr ⟨N, fun n hn h => hex ⟨n, hn, h⟩⟩

private theorem power_occurs {m : ℕ} (hm : 0 < m)
    (h : ¬ eventually (fun n => hit m (a n)))
    (h' : ¬ eventually (fun n => ¬ hit m (a n))) (k : ℕ) :
    ∃ n, a n = m^(k+1) := by
  by_contra! hmiss
  have hpow := settles (pow_pos hm _) hmiss
  simp only [hit, Nat.primeFactors_pow_succ] at hpow
  exact hpow.elim h h'


private theorem hit_mul {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    hit (x*y) z ↔ hit x z ∨ hit y z := by
  simp only [hit, Nat.primeFactors_mul hx.ne' hy.ne', Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, hz⟩
    · exact Or.inl ⟨p, hp, hz⟩
    · exact Or.inr ⟨p, hp, hz⟩
  · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
    · exact ⟨p, Or.inl hp, hz⟩
    · exact ⟨p, Or.inr hp, hz⟩

private theorem hit_prime {p x : ℕ} (hp : p.Prime) :
    hit p x ↔ p ∈ x.primeFactors := by
  simp only [hit, hp.primeFactors, Finset.mem_singleton, exists_eq_left]

private theorem no_constant_prime {p : ℕ} (hp : p.Prime) :
    ¬ eventually (fun n => hit p (a n)) := by
  rintro ⟨N, hN⟩
  have h (n : ℕ) (hn : N ≤ n) : p ∈ (a n).primeFactors := (hit_prime hp).mp (hN n hn)
  have hlast : hit (a (N+2)) (a (N+1)) := ⟨p, h _ (by omega), h _ (by omega)⟩
  have hprev : hit (a (N+2)) (a N) := ⟨p, h _ (by omega), h _ (by omega)⟩
  exact (chosen N).2.2.2.mp hlast hprev

private theorem bounded_primes (h : eventually (fun n => ¬ hit 2 (a n))) :
    ∃ W, ∀ n q, q ∈ (a n).primeFactors → q ≤ W := by
  classical
  obtain ⟨N, hN⟩ := h
  let B := (pre (N+2)).sum + 1
  let W := 2^B
  have hBW : B < W := Nat.lt_two_pow_self
  have hW : 0 < W := by omega
  have hWs : W.primeFactors = {2} := by
    have hB : B ≠ 0 := by dsimp [B]; omega
    rw [Nat.primeFactors_pow _ hB, Nat.prime_two.primeFactors]
  have small {x : ℕ} (hx : x ∈ pre (N+2)) : x < W :=
    lt_trans (Nat.lt_succ_of_le (List.le_sum_of_mem hx)) hBW
  have no2 (n : ℕ) (hn : N ≤ n) : 2 ∉ (a n).primeFactors :=
    fun ht => hN n hn ((hit_prime Nat.prime_two).mpr ht)
  refine ⟨W, fun n q hq => ?_⟩
  by_contra! hWq
  let ex : ∃ i, q ∈ (a i).primeFactors := ⟨n, hq⟩
  let i := Nat.find ex
  have hiq : q ∈ (a i).primeFactors := Nat.find_spec ex
  have hi : N+2 ≤ i := by
    by_contra! hl
    have hs := small (mem_pre.mpr ⟨i, hl, rfl⟩)
    have := Nat.le_of_mem_primeFactors hiq
    omega
  let j := i-2
  have hji : j+2 = i := by dsimp [j]; omega
  have hj : N ≤ j := by omega
  have gone (k : ℕ) (hk : k < i) : ¬ hit q (a k) :=
    fun ht => Nat.find_min ex hk ((hit_prime (Nat.prime_of_mem_primeFactors hiq)).mp ht)
  -- At the first occurrence of q, replacing one factor q by W preserves both overlaps.
  let d := a i / q
  have hd : d*q = a i := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hiq)
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro he
    have ha := (consecutive i).1
    simp [he] at hd
    omega
  have hqpos := Nat.pos_of_mem_primeFactors hiq
  have ht (k : ℕ) (hk : j ≤ k) (hki : k < i) :
      hit (d*W) (a k) ↔ hit (a i) (a k) := by
    have hw : ¬ hit W (a k) := by
      simpa only [hit, hWs, Finset.mem_singleton, exists_eq_left] using no2 k (hj.trans hk)
    rw [← hd, hit_mul hdpos hW, hit_mul hdpos hqpos, or_iff_left hw, or_iff_left (gone k hki)]
  have hchosen := chosen j
  rw [hji] at hchosen
  have hel : eligible j (d*W) := by
    refine ⟨Nat.mul_pos hdpos hW, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨k, hk, he⟩ := mem_pre.mp hm
      by_cases hkn : k < N
      · have hs := small (mem_pre.mpr ⟨k, by omega, rfl⟩)
        have hb := Nat.le_mul_of_pos_left W hdpos
        omega
      · apply no2 k (by omega)
        rw [he, Nat.primeFactors_mul hdpos.ne' hW.ne', hWs]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · intro he
      apply no2 (j+1) (by omega)
      rw [← he, Nat.primeFactors_mul hdpos.ne' hW.ne', hWs]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rw [ht (j+1) (by omega) (by omega), ht j le_rfl (by omega)]
      exact hchosen.2.2.2
  have hg := greedy hel
  rw [hji, ← hd] at hg
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hWq hdpos)) hg

private theorem uniform_absence (S : Finset ℕ)
    (h : ∀ p ∈ S, eventually (fun n => p ∉ (a n).primeFactors)) :
    ∃ N, ∀ n ≥ N, ∀ p ∈ S, p ∉ (a n).primeFactors := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨M, hM⟩ := h p (Finset.mem_insert_self _ _)
    obtain ⟨N, hN⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    refine ⟨max M N, fun n hn q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hM n ((le_max_left _ _).trans hn)
    · exact hN n ((le_max_right _ _).trans hn) q hq

private def varies (m : ℕ) : Prop :=
  (¬ eventually (fun n => hit m (a n))) ∧
    (¬ eventually (fun n => ¬ hit m (a n)))

private theorem some_prime_varies : ∃ p, p.Prime ∧ varies p := by
  classical
  by_contra h
  have absent (p : ℕ) (hp : p.Prime) : eventually (fun n => ¬ hit p (a n)) := by
    by_contra hh
    exact h ⟨p, hp, no_constant_prime hp, hh⟩
  obtain ⟨W, hW⟩ := bounded_primes (absent 2 Nat.prime_two)
  obtain ⟨N, hN⟩ := uniform_absence (Finset.range (W+1)) (fun p _ => by
    by_cases hp : p.Prime
    · simpa only [hit_prime hp] using absent p hp
    · exact ⟨0, fun n _ hm => hp (Nat.prime_of_mem_primeFactors hm)⟩)
  obtain ⟨M, hM⟩ := grows 1
  let n := max N M
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show a n ≠ 1 from
    ne_of_gt (hM n (le_max_right _ _)))
  have hm := hp.mem_primeFactors hd (consecutive n).1.ne'
  exact hN n (le_max_left _ _) p (Finset.mem_range.mpr (Nat.lt_succ_of_le (hW n p hm))) hm

private theorem support_after {m : ℕ} (hm : 1 < m) (hv : varies m) (N : ℕ) :
    ∃ n ≥ N, (a n).primeFactors = m.primeFactors := by
  let k := (pre N).sum + 1
  obtain ⟨n, he⟩ := power_occurs (by omega : 0 < m) hv.1 hv.2 k
  refine ⟨n, ?_, by rw [he, Nat.primeFactors_pow_succ]⟩
  by_contra! hl
  have hs := List.le_sum_of_mem (mem_pre.mpr ⟨n, hl, rfl⟩ : a n ∈ pre N)
  have hb : k+1 < m^(k+1) := Nat.lt_pow_self hm
  dsimp [k] at hb he
  omega

private theorem all_primes_vary {q : ℕ} (hq : q.Prime) : varies q := by
  classical
  obtain ⟨p, hp, hv⟩ := some_prime_varies
  by_cases hpq : p = q
  · exact hpq ▸ hv
  refine ⟨no_constant_prime hq, ?_⟩
  rintro ⟨N, hN⟩
  have hm : 1 < p*q := by
    have := Nat.le_mul_of_pos_right p hq.pos
    have := hp.one_lt
    omega
  have same (n : ℕ) (hn : N ≤ n) : hit (p*q) (a n) ↔ hit p (a n) := by
    rw [hit_mul hp.pos hq.pos, or_iff_left (hN n hn)]
  -- If q disappears, the overlap with p*q varies just as the overlap with p does.
  have hv' : varies (p*q) := by
    constructor
    · rintro ⟨M, hM⟩
      exact hv.1 ⟨max N M, fun n hn => (same n ((le_max_left _ _).trans hn)).mp
        (hM n ((le_max_right _ _).trans hn))⟩
    · rintro ⟨M, hM⟩
      exact hv.2 ⟨max N M, fun n hn h => hM n ((le_max_right _ _).trans hn)
        ((same n ((le_max_left _ _).trans hn)).mpr h)⟩
  obtain ⟨n, hn, he⟩ := support_after hm hv' N
  apply hN n hn
  rw [hit_prime hq, he, Nat.primeFactors_mul hp.ne_zero hq.ne_zero]
  exact Finset.mem_union_right _ hq.mem_primeFactors_self

private theorem surjective_positive (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  by_cases hone : m = 1
  · exact ⟨0, a_zero.trans hone.symm⟩
  by_contra! h
  rcases settles hm h with ⟨N, hN⟩ | ⟨N, hN⟩
  · obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (m+1)
    obtain ⟨n, hn, he⟩ := support_after hq.one_lt (all_primes_vary hq) N
    obtain ⟨p, hp, hp'⟩ := hN n hn
    rw [he, hq.primeFactors, Finset.mem_singleton] at hp'
    subst p
    have := Nat.le_of_mem_primeFactors hp
    omega
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hone
    obtain ⟨n, hn, he⟩ := support_after hp.one_lt (all_primes_vary hp) N
    apply hN n hn
    exact ⟨p, hp.mem_primeFactors hd hm.ne', he.symm ▸ hp.mem_primeFactors_self⟩

end OMA.S_oeis_a362552

theorem OMA.solution : type_of% @OMA.S_oeis_a362552.main :=
  ⟨fun n => (OMA.S_oeis_a362552.consecutive n).1,
    OMA.S_oeis_a362552.injective_a, OMA.S_oeis_a362552.surjective_positive⟩
