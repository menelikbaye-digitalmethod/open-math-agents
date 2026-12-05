import OMAStatements.S_oeis_a352098

/-!
# Admissibility and recurrence for the greedy sequence A352098

Source: https://oeis.org/A352098
Credit: @kelanok

An unused product of two primes is always available. Thus the sequence is
defined at every stage, is injective, and contains only non-prime-powers
greater than one. Every prime divides infinitely many terms. If the gcd tests admit a fixed number at infinitely many
stages, the greedy minimum eventually chooses it.
-/
namespace OMA.R_oeis_a352098_R1

open OMA.S_oeis_a352098

/-- Recurrence of admissible stages for each pair of distinct primes. -/
def H1 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = 2 →
  (∀ p ∈ S, {n : ℕ | p ∣ a (n+1)}.Infinite) →
  {n : ℕ | Disjoint (a (n+2)).primeFactors S ∧
    ((a (n+1)).primeFactors ∩ S).Nonempty ∧
    ((a (n+1)).primeFactors ∩ S).card < om (a (n+1)) ∧
    ((a (n+1)).primeFactors ∩ S).card < S.card}.Infinite

/-- Recurrence for each finite set of at least three distinct primes. -/
def H2 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 3 ≤ S.card →
  (∀ p ∈ S, {n : ℕ | p ∣ a (n+1)}.Infinite) →
  {n : ℕ | Disjoint (a (n+2)).primeFactors S ∧
    ((a (n+1)).primeFactors ∩ S).Nonempty ∧
    ((a (n+1)).primeFactors ∩ S).card < om (a (n+1)) ∧
    ((a (n+1)).primeFactors ∩ S).card < S.card}.Infinite

section

private lemma size_prefix (n : ℕ) : (prefixList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

private lemma stable (r n m : ℕ) (hr : r < n+2) (hm : n ≤ m) :
    (prefixList m).getD r 0 = (prefixList n).getD r 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prefixList, List.getD_append, ih]
    rw [size_prefix]; omega

private lemma read_at (n r : ℕ) (hr : r < n+2) : (prefixList n).getD r 0 = a (r+1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact (stable r n (n+r+1) hr (by omega)).symm.trans
    (stable r (r+1) (n+r+1) (by omega) (by omega))

private lemma appended (n : ℕ) : next (prefixList n) = a (n+3) := by
  have h := read_at (n+1) (n+2) (by omega)
  rw [prefixList, List.getD_append_right, size_prefix, Nat.sub_self] at h
  · exact h
  · rw [size_prefix]

private lemma last_two (n : ℕ) : ∃ t, (prefixList n).reverse = a (n+2) :: a (n+1) :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨a (n+1) :: t, by simp [prefixList, ht, appended]⟩

private lemma fresh (l : List ℕ) {i j p : ℕ} (hi : 2 ≤ om i) (hj : 0 < j)
    (hp : p.Prime) (hpi : p ∣ i) (hpj : ¬p ∣ j) :
    ∃ k : ℕ, k ∉ l ∧ Nat.gcd j k = 1 ∧ 1 < Nat.gcd i k ∧
      om (Nat.gcd i k) < om i ∧ om (Nat.gcd i k) < om k := by
  let bound := l.toFinset.sup id
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (bound+i+j+p+1)
  have hipos : 0 < i := by
    by_contra! z
    have hi0 : i = 0 := by omega
    simp [hi0, om] at hi
  have hqi : ¬q ∣ i := fun h => by have := Nat.le_of_dvd hipos h; omega
  have hqj : ¬q ∣ j := fun h => by have := Nat.le_of_dvd hj h; omega
  have hqp : q ≠ p := by omega
  have hbig : q ≤ q*p := Nat.le_mul_of_pos_right q hp.pos
  have hg : Nat.gcd i (q*p) = p := by
    rw [Nat.gcd_comm]; exact Nat.gcd_mul_of_coprime_of_dvd (hprime.coprime_iff_not_dvd.mpr hqi) hpi
  have hom : om (q*p) = 2 := by
    simp [om, Nat.primeFactors_mul hprime.ne_zero hp.ne_zero, hprime, hp, hqp]
  refine ⟨q*p, ?_, ?_, by rw [hg]; exact hp.one_lt, ?_, ?_⟩
  · intro h
    have hle : q*p ≤ bound := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    omega
  · exact ((hprime.coprime_iff_not_dvd.mpr hqj).mul_left (hp.coprime_iff_not_dvd.mpr hpj)).symm
  · have hone : om (Nat.gcd i (q*p)) = 1 := by simp [hg, om, hp]
    omega
  · rw [hg, hom]; simp [om, hp]

private lemma shape (n : ℕ) : (prefixList n).Nodup ∧ (∀ x ∈ prefixList n, 2 ≤ om x) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ a (n+1) ∧ ¬p ∣ a (n+2)) ∧
    (n = 0 ∨ (a (n+1)).Coprime (a (n+2))) := by
  induction n with
  | zero =>
    refine ⟨by decide, ?_, ⟨2, by decide, ?_, ?_⟩, Or.inl rfl⟩
    · intro x hx
      change x ∈ [6,15] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change 2 ≤ (2*3 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
        simp [show Nat.Prime 2 by decide, show Nat.Prime 3 by decide]
      · change 2 ≤ (3*5 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 ≠ 0)]
        simp [show Nat.Prime 3 by decide, show Nat.Prime 5 by decide]
    · change 2 ∣ 6; decide
    · change ¬2 ∣ 15; decide
  | succ n ih =>
    obtain ⟨nd, valid, ⟨p, hp, hpi, hpj⟩, _⟩ := ih
    obtain ⟨t, ht⟩ := last_two n
    have hi : a (n+1) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hj : a (n+2) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hjpos : 1 < a (n+2) := by
      have h := valid _ hj
      by_contra! hsmall
      interval_cases a (n+2) <;> simp [om] at h
    let k := next (prefixList n)
    have hk : k ∉ prefixList n ∧ Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
        om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k := by
      dsimp only [k, next]; rw [ht]
      exact Nat.sInf_mem (fresh _ (valid _ hi) (by omega) hp hpi hpj)
    have omk : 2 ≤ om k := by
      have hg := Nat.nonempty_primeFactors.mpr hk.2.2.1
      have := Finset.card_pos.mpr hg
      have h := hk.2.2.2.2
      unfold om at h ⊢; omega
    refine ⟨?_, ?_, ⟨(a (n+2)).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩, Or.inr ?_⟩
    · rw [prefixList, List.nodup_append_comm]; simpa [k] using And.intro hk.1 nd
    · intro x hx
      rw [prefixList, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (valid x) (fun e => e ▸ omk)
    · change ¬(a (n+2)).minFac ∣ a (n+3)
      rw [← appended]
      intro hd
      have h := Nat.dvd_gcd (Nat.minFac_dvd _) hd
      change (a (n+2)).minFac ∣ Nat.gcd (a (n+2)) k at h
      rw [hk.2.1] at h
      have := (Nat.minFac_prime (by omega : a (n+2) ≠ 1)).one_lt
      have := Nat.le_of_dvd Nat.one_pos h; omega

    · change (a (n+2)).Coprime (a (n+3))
      rw [← appended]; exact hk.2.1

private lemma distinct {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (eq : a m = a n) : m = n := by
  let l := prefixList (m+n)
  have hlen : l.length = m+n+2 := size_prefix _
  have hread (r : ℕ) (hr : 1 ≤ r) (hs : r ≤ m+n) : l[r-1]'(by omega) = a r := by
    rw [← List.getD_eq_getElem l 0]
    simpa [l, Nat.sub_add_cancel hr] using read_at (m+n) (r-1) (by omega)
  have aux := ((shape (m+n)).1.getElem_inj_iff (i := m-1) (j := n-1) (hi := by rw [size_prefix]; omega) (hj := by rw [size_prefix]; omega)).mp
    ((hread m hm (by omega)).trans (eq.trans (hread n hn (by omega)).symm))
  omega

private lemma appears (k : ℕ) (h :
    {n : ℕ | Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
      om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k}.Infinite) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  by_contra miss
  have inj : Function.Injective (fun n : ℕ => a (n+3)) := by
    intro i j e; have := distinct (by omega : 1 ≤ i+3) (by omega : 1 ≤ j+3) e; omega
  apply h
  apply ((Set.finite_Iic k).preimage inj.injOn).subset
  intro n hn
  have absent : k ∉ prefixList n := by
    intro hk
    obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp hk
    have sz := size_prefix n
    apply miss
    refine ⟨r+1, by omega, ?_⟩
    rw [← read_at n r (by omega), List.getD_eq_getElem _ _ hr, er]
  change a (n+3) ≤ k
  rw [← appended]
  obtain ⟨t, ht⟩ := last_two n
  unfold next; rw [ht]
  exact Nat.sInf_le ⟨absent, hn⟩

end

private lemma term_card (n : ℕ) (hn : 1 ≤ n) : 2 ≤ om (a n) := by
  apply (shape n).2.1
  unfold a; rw [List.getD_eq_getElem _ _ (by rw [size_prefix]; omega)]
  exact List.getElem_mem ..

private lemma term_gt_one (n : ℕ) (hn : 1 ≤ n) : 1 < a n := by
  have card := term_card n hn
  by_contra! hs
  interval_cases a n <;> simp [om] at card

/-- Every prime occurs as a divisor at arbitrarily late indices of the sequence. -/
theorem prime_recurs {q : ℕ} (hq : q.Prime) : {n : ℕ | q ∣ a (n+1)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  by_contra! missing
  let B := (Finset.range (N+1)).sup (fun r => a (r+1))
  let Q := q^(B+1)
  have val_bound {r : ℕ} (hd : q ∣ a (r+1)) : a (r+1) ≤ B := by
    have h := missing r hd
    exact Finset.le_sup (f := fun t => a (t+1)) (Finset.mem_range.mpr (by omega))
  have BQ : B < Q := calc
    B < 2^B := Nat.lt_two_pow_self
    _ ≤ q^B := Nat.pow_le_pow_left hq.two_le _
    _ ≤ q^(B+1) := Nat.pow_le_pow_right hq.pos (by omega)
  have Qpos : 0 < Q := by omega
  have Qle : Q ≤ Q^2 := by nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ Q by omega)]
  have inj : Function.Injective (fun r : ℕ => a (r+1)) := by
    intro x y e; have := distinct (by omega : 1 ≤ x+1) (by omega : 1 ≤ y+1) e; omega
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop (Q^2))
  let tail := fun t : ℕ => a (L+1+t+1)
  obtain ⟨t, ht⟩ := Nat.sInf_mem (Set.range_nonempty tail)
  let n := L+1+t
  let i := a (n+1)
  let j := a (n+2)
  let p := i.minFac
  have hi : Q^2 < i := hL n (by dsimp [n]; omega)
  have hj : Q^2 < j := hL (n+1) (by dsimp [n]; omega)
  have hqi : ¬q ∣ i := fun hd => by have := val_bound (r := n) hd; change i ≤ B at this; omega
  have hqj : ¬q ∣ j := fun hd => by have := val_bound (r := n+1) hd; change j ≤ B at this; omega
  have hil : 1 < i := term_gt_one _ (by omega)
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpi : p ∣ i := Nat.minFac_dvd _
  have hne : q ≠ p := fun e => hqi (e ▸ hpi)
  have cop := (shape n).2.2.2.resolve_left (by dsimp [n]; omega)
  have hpj : p.Coprime j := cop.coprime_dvd_left hpi
  have hg : Nat.gcd i (Q*p) = p := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd ((hq.coprime_iff_not_dvd.mpr hqi).pow_left _) hpi
  have hom : om (Q*p) = 2 := by
    rw [om, Nat.primeFactors_mul Qpos.ne' hp.ne_zero, Nat.primeFactors_prime_pow (by omega : B+1 ≠ 0) hq]
    simp [hp, hne]
  have absent : Q*p ∉ prefixList n := by
    intro hmem
    obtain ⟨r,hr,he⟩ := List.mem_iff_getElem.mp hmem
    have hread := read_at n r (by rw [← size_prefix]; exact hr)
    rw [List.getD_eq_getElem _ _ hr, he] at hread
    have hd : q ∣ a (r+1) := hread ▸ dvd_mul_of_dvd_left (dvd_pow_self q (by omega : B+1 ≠ 0)) p
    have hb := val_bound hd
    have := Nat.le_mul_of_pos_right Q hp.pos
    omega
  have hsmall : a (n+3) ≤ Q*p := by
    rw [← appended]; obtain ⟨u,hu⟩ := last_two n; unfold next; rw [hu]
    apply Nat.sInf_le
    have hic : 2 ≤ om i := term_card _ (by omega)
    have one : om (Nat.gcd i (Q*p)) = 1 := by simp [hg, om, hp]
    exact ⟨absent, (((hq.coprime_iff_not_dvd.mpr hqj).pow_left _).mul_left hpj).symm,
      by change 1 < Nat.gcd i (Q*p); rw [hg]; exact hp.one_lt,
      by change om (Nat.gcd i (Q*p)) < om i; omega,
      by change om (Nat.gcd i (Q*p)) < om (Q*p); omega⟩
  have ni : ¬i.Prime := by
    intro h
    have hic : 2 ≤ om i := term_card _ (by omega)
    simp [om, h] at hic
  have psq : p^2 ≤ i := Nat.minFac_sq_le_self (by omega) ni
  have strict : Q*p < i := by
    by_cases hh : p ≤ Q
    · have hmul := Nat.mul_le_mul_left Q hh
      nlinarith
    · have hmul := Nat.mul_lt_mul_of_pos_right (show Q < p by omega) hp.pos
      nlinarith
  have minimal := Nat.sInf_le (Set.mem_range_self (f := tail) (t+2))
  rw [← ht] at minimal
  change i ≤ a (n+3) at minimal
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352098.main := by
  intro h1 h2
  refine ⟨fun _ _ hm hn he => distinct hm hn he, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, rfl⟩
    have card := term_card n hn
    exact ⟨term_gt_one n hn, fun hp => by
      have := isPrimePow_iff_card_primeFactors_eq_one.mp hp; unfold om at card; omega⟩
  · rintro ⟨hk, hp⟩
    have hk0 : k ≠ 0 := by omega
    have hcard := Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hk).mp hp)
    have hs : ∀ p ∈ k.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
    have stages : {n : ℕ | Disjoint (a (n+2)).primeFactors k.primeFactors ∧
      ((a (n+1)).primeFactors ∩ k.primeFactors).Nonempty ∧
      ((a (n+1)).primeFactors ∩ k.primeFactors).card < om (a (n+1)) ∧
      ((a (n+1)).primeFactors ∩ k.primeFactors).card < k.primeFactors.card}.Infinite := by
      by_cases h : k.primeFactors.card = 2
      · exact h1 _ hs h (fun p hp => prime_recurs (hs p hp))
      · exact h2 _ hs (by omega) (fun p hp => prime_recurs (hs p hp))
    apply appears k (stages.mono ?_)
    intro n hn
    have hj := term_gt_one (n+2) (by omega)
    have hi := term_gt_one (n+1) (by omega)
    obtain ⟨disj, non, early, later⟩ := hn
    have hg := Nat.primeFactors_gcd (b := k) (by omega : a (n+1) ≠ 0) hk0
    rw [← hg] at non early later
    exact ⟨(Nat.disjoint_primeFactors (by omega : a (n+2) ≠ 0) hk0).mp disj,
      Nat.nonempty_primeFactors.mp non, early, later⟩

end OMA.R_oeis_a352098_R1
