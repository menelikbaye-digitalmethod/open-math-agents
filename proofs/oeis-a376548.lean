import OMAStatements.S_oeis_a376548

namespace OMA.S_oeis_a376548

private noncomputable def step (j : ℕ) := if InA046363 j then sopfr j else j.minFac

private theorem step_prime {j : ℕ} (h : 1 < j) : (step j).Prime := by
  unfold step
  split
  · rename_i h'
    exact h'.2.2
  · exact Nat.minFac_prime (by omega)

private theorem step_of_prime {p : ℕ} (h : p.Prime) : step p = p := by
  simp [step, InA046363, h]

private theorem sopfr_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sopfr (x * y) = sopfr x + sopfr y := by
  change ((x * y).factorization.sum fun p k => p * k) = _
  rw [Nat.factorization_mul hx hy, Finsupp.sum_add_index']
  · rfl
  · simp
  · simp [Nat.mul_add]

private theorem sopfr_pow {p k : ℕ} (hp : p.Prime) : sopfr (p ^ k) = p * k := by
  change ((p ^ k).factorization.sum fun p k => p * k) = _
  rw [hp.factorization_pow, Finsupp.sum_single_index]
  simp

private theorem sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simpa using (sopfr_pow (k := 1) hp)

private theorem two_mul_step {p : ℕ} (hp : p.Prime) :
    step (2 * p) = if (2 + p).Prime then 2 + p else 2 := by
  have h := hp.two_le
  have hd : 2 ∣ 2 * p := dvd_mul_right _ _
  have hn : ¬ (2 * p).Prime := by
    intro hh
    rcases (Nat.dvd_prime hh).mp hd with ha | ha <;> omega
  simp [step, InA046363, hn, show 1 < 2 * p by omega,
    sopfr_mul (by decide : 2 ≠ 0) hp.ne_zero, sopfr_prime hp,
    sopfr_prime Nat.prime_two, (Nat.minFac_eq_two_iff _).mpr hd]

private theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n <;> simp [tab, *]

private theorem a_succ (n : ℕ) : a (n + 1) = next (tab n) := by
  simp [a, tab, List.getD, tab_length]

private theorem tab_push (n : ℕ) : tab (n + 1) = tab n ++ [a (n + 1)] := by
  rw [a_succ, tab]

private theorem mem_tab {v n : ℕ} : v ∈ tab n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab_push, List.mem_append, ih]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨i, hi, hin, rfl⟩ | rfl)
      · exact ⟨i, hi, by omega, rfl⟩
      · exact ⟨n+1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi, hin, he⟩
      by_cases hh : i ≤ n
      · exact Or.inl ⟨i, hi, hh, he⟩
      · right
        exact (show a (n+1) = v by rwa [← show i = n+1 by omega]).symm

private theorem a_one : a 1 = 1 := by rw [a_succ]; simp [next, tab]

private theorem a_two : a 2 = 2 := by rw [a_succ]; simp [next, tab_length]

private theorem a_next {n : ℕ} (hn : 2 ≤ n) : a (n+1) = novel (tab n) (step (a n)) := by
  simp only [a_succ, next, tab_length, if_neg (show ¬ n < 2 by omega)]
  unfold step a
  split <;> rfl

private theorem novel_spec (l : List ℕ) {d : ℕ} (hd : 0 < d) :
    1 ≤ novel l d ∧ d ∣ novel l d ∧ novel l d ∉ l := by
  change sInf {m : ℕ | 1 ≤ m ∧ d ∣ m ∧ m ∉ l} ∈ {m : ℕ | 1 ≤ m ∧ d ∣ m ∧ m ∉ l}
  apply Nat.sInf_mem
  refine ⟨d * (l.sum + 1), ?_⟩
  refine ⟨Nat.mul_pos hd (by omega), dvd_mul_right _ _, ?_⟩
  intro h
  have hsum : d * (l.sum + 1) ≤ l.sum := List.le_sum_of_mem h
  have hh := Nat.le_mul_of_pos_left (l.sum + 1) hd
  omega

private theorem novel_le {l : List ℕ} {d v : ℕ} (hv : 1 ≤ v) (hd : d ∣ v)
    (hm : v ∉ l) : novel l d ≤ v :=
  Nat.sInf_le ⟨hv, hd, hm⟩

private theorem a_spec (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n ∧ a n ∉ tab (n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.add_sub_cancel]
    rcases n with _ | n
    · simp [a_one, tab]
    rcases n with _ | n
    · simp [a_two, tab, next]
    have hh := ih (by omega)
    change 1 ≤ a (n+2) ∧ a (n+2) ∉ tab (n+2-1) at hh
    have hj : 1 < a (n+2) := by
      by_contra! h
      apply hh.2
      rw [show a (n+2) = 1 by omega, mem_tab]
      exact ⟨1, by omega, by omega, a_one⟩
    rw [a_next (by omega)]
    obtain ⟨h₁, _, h₂⟩ := novel_spec (tab (n+2)) (step_prime hj).pos
    exact ⟨h₁, h₂⟩

private theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((a_spec j hj).2 (mem_tab.mpr ⟨i, hi, by omega, h⟩))
  · exact heq
  · exact False.elim ((a_spec i hi).2 (mem_tab.mpr ⟨j, hj, by omega, h.symm⟩))

private theorem a_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  have hs := a_spec n (by omega)
  by_contra! h
  exact hs.2 (mem_tab.mpr ⟨1, by omega, by omega, by rw [a_one]; omega⟩)

private theorem output {n : ℕ} (hn : 2 ≤ n) :
    step (a n) ∣ a (n+1) := by
  rw [a_next hn]
  exact (novel_spec _ (step_prime (a_gt_one hn)).pos).2.1

private def Seen (v : ℕ) : Prop := ∃ n, 1 ≤ n ∧ a n = v

-- A missing k-th multiple leaves only k - 1 possible outputs for these k steps.
private theorem seen_of_many {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (f : Fin k → ℕ) (hf : Function.Injective f)
    (hn : ∀ i, 2 ≤ f i) (hs : ∀ i, step (a (f i)) = p) :
    Seen (k * p) := by
  classical
  by_contra hmiss
  have hb (i : Fin k) : a (f i + 1) < k * p := by
    have hle : a (f i + 1) ≤ k*p := by
      rw [a_next (hn i), hs i]
      apply novel_le (Nat.mul_pos hk hp) (dvd_mul_left _ _)
      exact fun h => by
        obtain ⟨n, ha, _, hc⟩ := mem_tab.mp h
        exact hmiss ⟨n, ha, hc⟩
    exact lt_of_le_of_ne hle fun h => hmiss ⟨f i+1, by omega, h⟩
  have hd (i : Fin k) : p ∣ a (f i+1) := hs i ▸ output (hn i)
  let g (i : Fin k) : ℕ := a (f i+1) / p
  have hg (i : Fin k) : p * g i = a (f i+1) := Nat.mul_div_cancel' (hd i)
  have hgpos (i : Fin k) : 0 < g i := by
    have h := (a_spec (f i+1) (by omega)).1
    by_contra! hz
    have he : g i = 0 := by omega
    have hz' : 0 = a (f i+1) := by simpa [he] using hg i
    omega
  have hglt (i : Fin k) : g i < k := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [hg, Nat.mul_comm p k]
    exact hb i
  let e (i : Fin k) : Fin (k-1) := ⟨g i-1, by have := hgpos i; have := hglt i; omega⟩
  have he : Function.Injective e := by
    intro i j hij
    have h' := congrArg Fin.val hij
    change g i - 1 = g j - 1 at h'
    have hgi := hgpos i
    have hgj := hgpos j
    have hge : g i = g j := by omega
    have heq : a (f i+1) = a (f j+1) := by rw [← hg i, ← hg j, hge]
    have := a_inj (by omega) (by omega) heq
    exact hf (by omega)
  have hc := Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin] at hc
  omega


private def Active (p : ℕ) : Set ℕ := {n | 2 ≤ n ∧ step (a n) = p}

private theorem finite_active {p v : ℕ} (hv : 0 < v) (hd : p ∣ v) (hm : ¬ Seen v) :
    (Active p).Finite := by
  apply Set.Finite.of_injOn (f := fun n => a (n+1)) (t := Set.Iic v)
  · rintro n ⟨hn, hs⟩
    change a (n+1) ≤ v
    rw [a_next hn, hs]
    apply novel_le hv hd
    intro h
    obtain ⟨i, hi, _, he⟩ := mem_tab.mp h
    exact hm ⟨i, hi, he⟩
  · intro i _ j _ hij
    have := a_inj (by omega) (by omega) hij
    omega
  · exact Set.finite_Iic v

private theorem seen_active {v : ℕ} (hv : 1 < v) (hs : Seen v) :
    ∃ n ∈ Active (step v), a n = v := by
  obtain ⟨n, hn, he⟩ := hs
  have hh : 2 ≤ n := by
    by_contra! h
    rw [show n = 1 by omega, a_one] at he
    omega
  exact ⟨n, ⟨hh, congrArg step he⟩, he⟩

private theorem large_missing {v p B : ℕ} (hv : 1 < v) (hs : step v = p)
    (hbound : ∀ n ∈ Active p, n ≤ B) (hbig : (tab B).sum < v) : ¬ Seen v := by
  intro he
  obtain ⟨n, hn, heq⟩ := seen_active hv he
  rw [hs] at hn
  have hl := List.le_sum_of_mem (mem_tab.mpr ⟨n, hn.1.trans' (by decide), hbound n hn, heq⟩)
  omega

private theorem step_even_of_even_sum {v : ℕ} (hd : 2 ∣ v)
    (hs : 2 < sopfr v) (he : 2 ∣ sopfr v) : step v = 2 := by
  have hp : ¬ (sopfr v).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp he with h' | h' <;> omega
  simp [step, InA046363, hp, (Nat.minFac_eq_two_iff _).mpr hd]

private theorem twice_prime_seen {p : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (ha : (Active p).Nonempty) : Seen (2*p) := by
  obtain ⟨i, hi⟩ := ha
  have hseen : Seen p := by
    simpa using seen_of_many hp.pos (k := 1) (by decide) (fun _ => i)
      (fun x y _ => Fin.eq_of_val_eq (by have := x.isLt; have := y.isLt; omega))
      (fun _ => hi.1) (fun _ => hi.2)
  obtain ⟨n, hn, he⟩ := hseen
  have h3 : 3 ≤ n := by
    by_contra! h
    interval_cases n <;> simp_all [a_one, a_two]
    omega
  have hd := output (n := n-1) (by omega : 2 ≤ n-1)
  rw [show n-1+1 = n by omega, he] at hd
  have hp₁ := step_prime (a_gt_one (n := n-1) (by omega))
  have hs := (Nat.prime_dvd_prime_iff_eq hp₁ hp).mp hd
  let f (i : Fin 2) := n-1+i.val
  apply seen_of_many hp.pos (by decide) f
  · intro x y h
    exact Fin.eq_of_val_eq (by dsimp [f] at h; omega)
  · intro x
    dsimp [f]
    omega
  · intro x
    fin_cases x
    · simpa [f] using hs
    · simpa [f, show n-1+1 = n by omega, he] using step_of_prime hp

private theorem not_three_dvd_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) : ¬ 3 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega

private theorem all_even {v : ℕ} (hv : 0 < v) (hd : 2 ∣ v) : Seen v := by
  classical
  by_contra hmiss
  obtain ⟨B, hB⟩ := (finite_active hv hd hmiss).bddAbove
  have hbound : ∀ n ∈ Active 2, n ≤ B := fun _ hn => hB hn
  let C := (tab B).sum + 3
  -- If 2 is selected only through index B, a sufficiently large even number
  -- with even sopfr is absent. Each prime divides a number of this form.
  have hfin (p : ℕ) (hp : p.Prime) : (Active p).Finite := by
    let w := 2^C * p^2
    have hw : (tab B).sum < w := by
      have h₁ := C.lt_two_pow_self
      have h₂ : 2^C ≤ w := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      change (tab B).sum + 3 < 2^C at h₁
      omega
    have hw₁ : 1 < w := by
      have h₁ := C.lt_two_pow_self
      have h₂ : 2^C ≤ w := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      change (tab B).sum + 3 < 2^C at h₁
      omega
    have hds : 2 ∣ w := dvd_mul_of_dvd_left (dvd_pow_self 2 (by dsimp [C]; omega)) _
    have hsp : sopfr w = 2*C+p*2 := by
      dsimp [w]
      rw [sopfr_mul (by positivity) (pow_ne_zero _ hp.ne_zero),
        sopfr_pow Nat.prime_two, sopfr_pow hp]
    have hst : step w = 2 := by
      apply step_even_of_even_sum hds
      · rw [hsp]
        dsimp [C]
        omega
      · rw [hsp]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact finite_active (by omega) (dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) _)
      (large_missing hw₁ hst hbound hw)
  have hlarge : ∃ p, C < p ∧ p.Prime ∧ (Active p).Nonempty := by
    by_contra! hh
    have hcover : Set.Ici (2 : ℕ) ⊆ ⋃ p ∈ Set.Iic C, if p.Prime then Active p else ∅ := by
      intro n hn
      have hn' : 2 ≤ n := hn
      have hp := step_prime (a_gt_one hn')
      have ha : n ∈ Active (step (a n)) := ⟨hn', rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨_, by
        change step (a n) ≤ C
        by_contra! h
        simp [hh _ h hp] at ha, by simpa [hp] using ha⟩
    have hf : (⋃ p ∈ Set.Iic C, if p.Prime then Active p else ∅).Finite := by
      apply (Set.finite_Iic C).biUnion
      intro p _
      split
      · exact hfin p ‹p.Prime›
      · exact Set.finite_empty
    obtain ⟨M, hM⟩ := (hf.subset hcover).bddAbove
    have h := hM (show max M 2 + 1 ∈ Set.Ici (2 : ℕ) by
      change 2 ≤ max M 2 + 1
      omega)
    change max M 2 + 1 ≤ M at h
    omega
  -- A large selected prime p forces 2 * p to occur. Since that term cannot
  -- select 2, it must select the prime p + 2.
  have twin {p : ℕ} (hpC : C < p) (hp : p.Prime) (ha : (Active p).Nonempty) :
      (2+p).Prime ∧ (Active (2+p)).Nonempty := by
    have hp' : 2 < p := by dsimp [C] at hpC; omega
    have hs := twice_prime_seen hp hp' ha
    have hmul : (tab B).sum < 2*p := by dsimp [C] at hpC; omega
    by_cases ht : (2+p).Prime
    · obtain ⟨n, hn, _⟩ := seen_active (show 1 < 2*p by omega) hs
      rw [two_mul_step hp, if_pos ht] at hn
      exact ⟨ht, ⟨n, hn⟩⟩
    · exact False.elim (large_missing (show 1 < 2*p by omega)
        (by rw [two_mul_step hp, if_neg ht]) hbound hmul hs)
  obtain ⟨p, hpC, hp, ha⟩ := hlarge
  obtain ⟨hq, hb⟩ := twin hpC hp ha
  obtain ⟨hr, _⟩ := twin (by omega) hq hb
  have hp' : 3 < p := by dsimp [C] at hpC; omega
  have hnp := not_three_dvd_prime hp hp'
  have hnq := not_three_dvd_prime hq (by omega)
  have hnr := not_three_dvd_prime hr (by omega)
  omega


-- Trading three factors of 2 for two factors of 3 preserves sopfr.
private theorem many_from_even {q k : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hlarge : 6*k+5 ≤ q) : Seen (k*q) := by
  classical
  let t (i : Fin k) := (q-3)/2 - 3*i.val
  let s (i : Fin k) := 2*i.val + 1
  let w (i : Fin k) := 2^(t i)*3^(s i)
  have ht (i : Fin k) : 0 < t i := by
    have := i.isLt
    dsimp [t]
    omega
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  have hw (i : Fin k) : 2 ∣ w i :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (ht i).ne') _
  have hw1 (i : Fin k) : 1 < w i := by
    have hpos : 0 < w i := by dsimp [w]; positivity
    have := Nat.le_of_dvd hpos (hw i)
    omega
  have hstep (i : Fin k) : step (w i) = q := by
    have hh : sopfr (w i) = q := by
      dsimp [w]
      rw [sopfr_mul (by positivity) (by positivity), sopfr_pow Nat.prime_two,
        sopfr_pow Nat.prime_three]
      have := i.isLt
      dsimp [t, s]
      omega
    have hcomp : ¬ (w i).Prime := by
      intro hp
      have hd : 3 ∣ w i := dvd_mul_of_dvd_right
        (dvd_pow_self 3 (by dsimp [s]; omega)) _
      rcases (Nat.dvd_prime hp).mp (hw i) with h | h
      · omega
      · rw [← h] at hd
        norm_num at hd
    simp [step, InA046363, hh, hq, hcomp, hw1 i]
  have hfactor (i : Fin k) : (w i).factorization 3 = s i := by
    dsimp [w]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  have hwinj : Function.Injective w := by
    intro i j h
    have he := congrArg (fun n : ℕ => n.factorization 3) h
    change (w i).factorization 3 = (w j).factorization 3 at he
    rw [hfactor, hfactor] at he
    dsimp [s] at he
    exact Fin.eq_of_val_eq (by omega)
  have hex (i : Fin k) : ∃ n, 2 ≤ n ∧ step (a n) = q ∧ a n = w i := by
    obtain ⟨n, hn, he⟩ := seen_active (hw1 i) (all_even (by have := hw1 i; omega) (hw i))
    exact ⟨n, hn.1, hn.2.trans (hstep i), he⟩
  choose f hf using hex
  apply seen_of_many hq.pos hk f
  · intro i j hij
    apply hwinj
    rw [← (hf i).2.2, ← (hf j).2.2, hij]
  · exact fun i => (hf i).1
  · exact fun i => (hf i).2.1

private theorem step_two_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : 2 < p) (hpq : p < q) : step (p*q) = p := by
  have hm : ¬ (p*q).Prime := by
    rw [Nat.prime_mul_iff]
    have := hq.two_le
    omega
  have hsum : ¬ (p+q).Prime := by
    have h₁ := hp.eq_two_or_odd.resolve_left (by omega)
    have h₂ := hq.eq_two_or_odd.resolve_left (by omega)
    intro hh
    rcases hh.eq_two_or_odd with he | he <;> omega
  have hmin : (p*q).minFac = p := by
    have hprod : 1 < p*q := by
      have := Nat.le_mul_of_pos_right p hq.pos
      omega
    have hpr := Nat.minFac_prime (show p*q ≠ 1 by omega)
    rcases hpr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    · have he := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      have hle := Nat.minFac_le_of_dvd (show 2 ≤ p by omega) (dvd_mul_right p q)
      omega
  simp [step, InA046363, hm, sopfr_mul hp.ne_zero hq.ne_zero, sopfr_prime hp,
    sopfr_prime hq, hsum, hmin]

private theorem all_seen {v : ℕ} (hv : 1 ≤ v) : Seen v := by
  by_cases h₁ : v = 1
  · exact ⟨1, by decide, a_one.trans h₁.symm⟩
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime h₁
  have hpd : p ∣ v := Nat.minFac_dvd v
  by_cases h₂ : p = 2
  · exact all_even hv (h₂ ▸ hpd)
  by_contra hmiss
  obtain ⟨B, hB⟩ := (finite_active hv hpd hmiss).bddAbove
  -- The even terms force p * q to occur for large primes q. Its least
  -- prime factor is p, and its even sopfr makes it select p.
  obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (6*p+5+(tab B).sum+1)
  have hqseen := many_from_even hq hp.pos (by omega : 6*p+5 ≤ q)
  have hstep := step_two_odd_primes hp hq (by have := hp.two_le; omega) (by omega)
  have hle := Nat.le_mul_of_pos_left q hp.pos
  exact large_missing (by omega) hstep (fun _ hn => hB hn) (by omega) hqseen

end OMA.S_oeis_a376548

open OMA.S_oeis_a376548 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376548.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact (a_spec n hn).1
  · exact fun _ hi _ hj h => a_inj hi hj h
  · exact fun _ hv => all_seen hv
