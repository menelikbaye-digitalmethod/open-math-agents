import OMAStatements.S_oeis_a338444

namespace Proof_S_oeis_a338444

open OMA.S_oeis_a338444 (Valid LexLeast)

-- Build the odd sequence by choosing the least unused eligible value at each step.
private lemma not_two_dvd_prime {p : ℕ} (hp : p.Prime) (h : 2 < p) : ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

private def Eligible (s : Finset ℕ × ℕ) (m : ℕ) : Prop :=
  Squarefree m ∧ ¬ 2 ∣ m ∧ m ∉ s.1 ∧ (max 1 s.2).Coprime m

private lemma eligible_exists (s : Finset ℕ × ℕ) : ∃ m, Eligible s m := by
  obtain ⟨p, hle, hp⟩ :=
    Nat.exists_infinite_primes (max (max 2 (s.1.sup id)) (max 1 s.2) + 1)
  have hlarge : max (max 2 (s.1.sup id)) (max 1 s.2) < p := by omega
  simp only [max_lt_iff] at hlarge
  refine ⟨p, (Irreducible.squarefree hp), not_two_dvd_prime hp hlarge.1.1, ?_, ?_⟩
  · intro hm
    exact (not_le_of_gt hlarge.1.2) (Finset.le_sup (f := id) hm)
  · exact (Nat.coprime_of_lt_prime (by omega) (max_lt_iff.mpr hlarge.2) hp).symm

private noncomputable def pick (s : Finset ℕ × ℕ) : ℕ := by
  classical
  exact Nat.find (eligible_exists s)

private noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 1)
  | n + 1 => (insert (pick (state n)) (state n).1, pick (state n))

private noncomputable def d (n : ℕ) : ℕ := pick (state n)

private lemma d_spec (n : ℕ) : Eligible (state n) (d n) := by
  classical
  exact Nat.find_spec (eligible_exists (state n))

private lemma d_sq (n : ℕ) : Squarefree (d n) := (d_spec n).1

private lemma d_odd (n : ℕ) : ¬ 2 ∣ d n := (d_spec n).2.1

private lemma d_pos (n : ℕ) : 0 < d n := Nat.pos_of_ne_zero (d_sq n).ne_zero

private lemma state_mem (n m : ℕ) : m ∈ (state n).1 ↔ ∃ j < n, d j = m := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    change m ∈ insert (d n) (state n).1 ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨j, hj, he⟩)
      · exact ⟨n, by omega, h.symm⟩
      · exact ⟨j, by omega, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j = n
      · subst j
        exact Or.inl he.symm
      · exact Or.inr ⟨j, by omega, he⟩

private lemma d_injective : Function.Injective d := by
  have hlt {i j : ℕ} (h : i < j) : d i ≠ d j := by
    intro he
    exact (d_spec j).2.2.1 ((state_mem j (d j)).2 ⟨i, h, he⟩)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hlt h he)
  · exact h
  · exact False.elim (hlt h he.symm)

private lemma last_eq (n : ℕ) : max 1 (state (n + 1)).2 = d n :=
  max_eq_right (d_pos n)

private lemma d_coprime (n : ℕ) : (d n).Coprime (d (n + 1)) := by
  simpa only [Eligible, last_eq] using (d_spec (n + 1)).2.2.2

private lemma d_min {n m : ℕ} (hm : Eligible (state n) m) : d n ≤ m := by
  classical
  exact Nat.find_min' (eligible_exists (state n)) hm

private lemma d_zero : d 0 = 1 := by
  have h : d 0 ≤ 1 := d_min (by simp [Eligible, state])
  have := d_pos 0
  omega

private lemma d_min_succ {n m : ℕ} (hm : Squarefree m) (ho : ¬ 2 ∣ m)
    (hf : ∀ j < n + 1, d j ≠ m) (hc : (d n).Coprime m) : d (n + 1) ≤ m :=
  d_min ⟨hm, ho, fun h => by
    obtain ⟨j, hj, he⟩ := (state_mem (n + 1) m).1 h
    exact hf j hj he, by simpa only [last_eq] using hc⟩

private lemma eventually_gt (m : ℕ) : ∃ N, ∀ n ≥ N, m < d n := by
  have hfin : (d ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage d_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra! h
  have hle : n ≤ N := hN (show n ∈ d ⁻¹' Set.Iic m from h)
  omega

-- An omitted value must share a prime factor with every sufficiently late term.
private lemma missing {m : ℕ} (hm : Squarefree m) (ho : ¬ 2 ∣ m)
    (hmiss : ∀ j, d j ≠ m) : ∃ N, ∀ n ≥ N, ¬ (d n).Coprime m := by
  obtain ⟨N, hN⟩ := eventually_gt m
  exact ⟨N, fun n hn hc =>
    (not_le_of_gt (hN (n + 1) (by omega))) (d_min_succ hm ho (fun j _ => hmiss j) hc)⟩

private lemma no_shared_prime {p x y : ℕ} (hp : p.Prime) (hc : x.Coprime y)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  have hd := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

private lemma prime_occurs {p : ℕ} (hp : p.Prime) (ho : ¬ 2 ∣ p) : ∃ j, d j = p := by
  by_contra! hmiss
  obtain ⟨N, hN⟩ := missing (Irreducible.squarefree hp) ho hmiss
  have hd (n : ℕ) (hn : N ≤ n) : p ∣ d n :=
    hp.dvd_iff_not_coprime.mpr (fun h => hN n hn h.symm)
  exact no_shared_prime hp (d_coprime N) (hd N le_rfl) (hd (N + 1) (by omega))

private lemma odd_occurs {m : ℕ} (hm : Squarefree m) (ho : ¬ 2 ∣ m) : ∃ j, d j = m := by
  by_contra! hmiss
  obtain ⟨N, hN⟩ := missing hm ho hmiss
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max m 2) ((state N).1.sup id) + 1)
  have hlarge : max (max m 2) ((state N).1.sup id) < p := by omega
  simp only [max_lt_iff] at hlarge
  obtain ⟨j, hj⟩ := prime_occurs hp (not_two_dvd_prime hp hlarge.1.2)
  have hNj : N ≤ j := by
    by_contra! hn
    exact (not_le_of_gt hlarge.2) (Finset.le_sup (f := id) ((state_mem N p).2 ⟨j, hn, hj⟩))
  exact hN j hNj (hj ▸ Nat.coprime_of_lt_prime hm.ne_zero hlarge.1.1 hp)

-- Consecutive odd choices x and y form the block x, 2*x, 2*y, y.
private noncomputable def t (i : ℕ) : ℕ :=
  if i % 4 = 1 ∨ i % 4 = 2 then 2 * d (i / 2) else d (i / 2)

private lemma t0 (k : ℕ) : t (4 * k) = d (2 * k) := by
  have h₁ : (4 * k) % 4 = 0 := by omega
  have h₂ : (4 * k) / 2 = 2 * k := by omega
  simp [t, h₁, h₂]

private lemma t1 (k : ℕ) : t (4 * k + 1) = 2 * d (2 * k) := by
  have h₁ : (4 * k + 1) % 4 = 1 := by omega
  have h₂ : (4 * k + 1) / 2 = 2 * k := by omega
  simp [t, h₁, h₂]

private lemma t2 (k : ℕ) : t (4 * k + 2) = 2 * d (2 * k + 1) := by
  have h₁ : (4 * k + 2) % 4 = 2 := by omega
  have h₂ : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  simp [t, h₁, h₂]

private lemma t3 (k : ℕ) : t (4 * k + 3) = d (2 * k + 1) := by
  have h₁ : (4 * k + 3) % 4 = 3 := by omega
  have h₂ : (4 * k + 3) / 2 = 2 * k + 1 := by omega
  simp [t, h₁, h₂]

private lemma t_pair (j : ℕ) :
    (t (2 * j) = d j ∧ t (2 * j + 1) = 2 * d j) ∨
    (t (2 * j) = 2 * d j ∧ t (2 * j + 1) = d j) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 :=
    ⟨j / 2, by omega⟩
  · left
    rw [show 2 * (2 * k) = 4 * k by omega]
    exact ⟨t0 k, t1 k⟩
  · right
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega]
    exact ⟨t2 k, t3 k⟩

private lemma pair_seen (j : ℕ) :
    (∃ i < 2 * j + 2, t i = d j) ∧ (∃ i < 2 * j + 2, t i = 2 * d j) := by
  rcases t_pair j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨2 * j, by omega, h₁⟩, ⟨2 * j + 1, by omega, h₂⟩⟩
  · exact ⟨⟨2 * j + 1, by omega, h₂⟩, ⟨2 * j, by omega, h₁⟩⟩

private lemma t_sq (i : ℕ) : Squarefree (t i) := by
  unfold t
  split
  · exact Nat.squarefree_mul_iff.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (d_odd _), Nat.squarefree_two, d_sq _⟩
  · exact d_sq _

private lemma two_dvd_t (i : ℕ) : 2 ∣ t i ↔ i % 4 = 1 ∨ i % 4 = 2 := by
  by_cases h : i % 4 = 1 ∨ i % 4 = 2
  · simp [t, h]
  · simp [t, h, d_odd]

private lemma prime_dvd_t {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) :
    p ∣ t i ↔ p ∣ d (i / 2) := by
  have h : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  unfold t
  split
  · simp [hp.dvd_mul, h]
  · rfl

private lemma t_injective : Function.Injective t := by
  intro i j he
  have hpar : (i % 4 = 1 ∨ i % 4 = 2) ↔ (j % 4 = 1 ∨ j % 4 = 2) := by
    rw [← two_dvd_t, ← two_dvd_t, he]
  have hquot : i / 2 = j / 2 := by
    by_cases hi : i % 4 = 1 ∨ i % 4 = 2
    · have hj := hpar.mp hi
      simp only [t, if_pos hi, if_pos hj] at he
      apply d_injective
      omega
    · have hj := fun h => hi (hpar.mpr h)
      simp only [t, if_neg hi, if_neg hj] at he
      exact d_injective he
  omega

private lemma t_gap {p i : ℕ} (hp : p.Prime) (hi : p ∣ t i) : ¬ p ∣ t (i + 2) := by
  by_cases he : p = 2
  · subst p
    rw [two_dvd_t] at hi ⊢
    omega
  · rw [prime_dvd_t hp he] at hi ⊢
    have hq : (i + 2) / 2 = i / 2 + 1 := by omega
    rw [hq]
    exact no_shared_prime hp (d_coprime _) hi

private lemma t_neighbor {p i : ℕ} (hp : p.Prime) (hi : p ∣ t i) :
    p ∣ t (i + 1) ∨ ∃ j, i = j + 1 ∧ p ∣ t j := by
  by_cases he : p = 2
  · subst p
    rcases (two_dvd_t i).1 hi with h | h
    · exact Or.inl ((two_dvd_t _).2 (Or.inr (by omega)))
    · exact Or.inr ⟨i - 1, by omega, (two_dvd_t _).2 (Or.inl (by omega))⟩
  · rw [prime_dvd_t hp he] at hi
    by_cases h : i % 2 = 0
    · left
      rw [prime_dvd_t hp he, show (i + 1) / 2 = i / 2 by omega]
      exact hi
    · right
      refine ⟨i - 1, by omega, ?_⟩
      rw [prime_dvd_t hp he, show (i - 1) / 2 = i / 2 by omega]
      exact hi

private noncomputable def b (n : ℕ) : ℕ := t (n - 1)

private lemma b_at (i : ℕ) : b (i + 1) = t i := by simp [b]

private lemma b_valid : Valid b := by
  refine ⟨fun n _ => t_sq _, ?_, ?_, ?_⟩
  · intro m n hm hn hne he
    have h := t_injective he
    omega
  · intro p hp N
    by_cases h : p ∣ t N
    · exact ⟨N + 3, by omega, by simpa only [b_at] using t_gap hp h⟩
    · exact ⟨N + 1, by omega, by simpa only [b_at] using h⟩
  · intro p hp s l hs hl hr hprev hlast
    have hs' : p ∣ t (s - 1) := by simpa [b] using hr 0 (by omega)
    have hle : l ≤ 2 := by
      by_contra! h
      have hbad := t_gap hp hs'
      apply hbad
      have he : s - 1 + 2 = s + 2 - 1 := by omega
      rw [he]
      exact hr 2 h
    have hne : l ≠ 1 := by
      intro he
      subst l
      rcases t_neighbor hp hs' with h | ⟨j, hj, hd⟩
      · apply hlast
        change p ∣ t (s + 1 - 1)
        rwa [show s + 1 - 1 = s - 1 + 1 by omega]
      · rcases hprev with h | h
        · omega
        · apply h
          change p ∣ t (s - 1 - 1)
          rwa [show s - 1 - 1 = j by omega]
    omega

-- At a run's start, validity determines the next two divisibility decisions.
private lemma run_at {a : ℕ → ℕ} (ha : Valid a) {p s : ℕ} (hp : p.Prime)
    (hs : p ∣ a (s + 1)) (hprev : s = 0 ∨ ¬ p ∣ a s) :
    p ∣ a (s + 2) ∧ ¬ p ∣ a (s + 3) := by
  classical
  have hex : ∃ l, 1 ≤ l ∧ ¬ p ∣ a (s + 1 + l) := by
    obtain ⟨n, hn, hnd⟩ := ha.2.2.1 p hp (s + 2)
    refine ⟨n - (s + 1), by omega, ?_⟩
    rwa [show s + 1 + (n - (s + 1)) = n by omega]
  let l := Nat.find hex
  have hl : 1 ≤ l ∧ ¬ p ∣ a (s + 1 + l) := Nat.find_spec hex
  have hr : ∀ i < l, p ∣ a (s + 1 + i) := by
    intro i hi
    cases i with
    | zero => exact hs
    | succ i =>
      by_contra hd
      exact Nat.find_min hex hi ⟨by omega, hd⟩
  have hb : s + 1 = 1 ∨ ¬ p ∣ a (s + 1 - 1) := by simpa using hprev
  have he : l = 2 := ha.2.2.2 p hp (s + 1) l (by omega) hl.1 hr hb hl.2
  exact ⟨hr 1 (by omega), by simpa only [he] using hl.2⟩

private def Prefix (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ j < n, a (j + 1) = t j

private lemma run_in_prefix {a : ℕ → ℕ} (ha : Valid a) {n p s : ℕ} (h : Prefix a n)
    (hp : p.Prime) (hs : s < n) (hd : p ∣ t s) (hb : s = 0 ∨ ¬ p ∣ t (s - 1)) :
    p ∣ a (s + 2) ∧ ¬ p ∣ a (s + 3) := by
  refine run_at ha hp (by simpa only [h s hs] using hd) ?_
  rcases hb with hb | hb
  · exact Or.inl hb
  · by_cases he : s = 0
    · exact Or.inl he
    · right
      have hh := h (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at hh
      rwa [hh]

private lemma force {a : ℕ → ℕ} (ha : Valid a) {n p j : ℕ} (h : Prefix a n)
    (hp : p.Prime) (hn : j + 1 = n) (hd : p ∣ t j)
    (hb : j = 0 ∨ ¬ p ∣ t (j - 1)) : p ∣ a (n + 1) := by
  subst n
  exact (run_in_prefix ha h hp (by omega) hd hb).1

private lemma forbid {a : ℕ → ℕ} (ha : Valid a) {n p j : ℕ} (h : Prefix a n)
    (hp : p.Prime) (hn : j + 2 = n) (hd : p ∣ t j) (he : p ∣ t (j + 1)) :
    ¬ p ∣ a (n + 1) := by
  subst n
  have hb : j = 0 ∨ ¬ p ∣ t (j - 1) := by
    by_cases hz : j = 0
    · exact Or.inl hz
    · right
      intro hh
      apply t_gap hp hh
      rwa [show j - 1 + 2 = j + 1 by omega]
  exact (run_in_prefix ha h hp (by omega) hd hb).2

private lemma sq_dvd {m n : ℕ} (hm : Squarefree m) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ n) : m ∣ n := by
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id ?_) (Nat.prod_primeFactors_dvd n)
  intro p hp
  obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpp, h p hpp hd, hn⟩

private lemma even_part {m : ℕ} (hm : Squarefree m) (he : 2 ∣ m) :
    ∃ u, Squarefree u ∧ ¬ 2 ∣ u ∧ m = 2 * u := by
  obtain ⟨u, rfl⟩ := he
  obtain ⟨hc, _, hu⟩ := Nat.squarefree_mul_iff.mp hm
  exact ⟨u, hu, Nat.prime_two.coprime_iff_not_dvd.mp hc, rfl⟩

private lemma odd_part {m : ℕ} (hm : Squarefree m) :
    ∃ u, Squarefree u ∧ ¬ 2 ∣ u ∧ (m = u ∨ m = 2 * u) := by
  by_cases he : 2 ∣ m
  · obtain ⟨u, hu, ho, heq⟩ := even_part hm he
    exact ⟨u, hu, ho, Or.inr heq⟩
  · exact ⟨m, hm, he, Or.inl rfl⟩

private lemma not_seen {a : ℕ → ℕ} (ha : Valid a) {n j u : ℕ} (h : Prefix a n)
    (hj : 2 * j + 2 ≤ n) (hu : a (n + 1) = u ∨ a (n + 1) = 2 * u) : d j ≠ u := by
  intro he
  have hv : ∃ i < 2 * j + 2, t i = a (n + 1) := by
    rcases hu with hu | hu
    · rw [hu, ← he]
      exact (pair_seen j).1
    · rw [hu, ← he]
      exact (pair_seen j).2
  obtain ⟨i, hi, hi'⟩ := hv
  apply ha.2.1 (i + 1) (n + 1) (by omega) (by omega) (by omega)
  exact (h i (by omega)).trans hi'

-- Compare each position of the block against any valid sequence with the same prefix.
private lemma t_min_zero {a : ℕ → ℕ} (ha : Valid a) (k : ℕ) (h : Prefix a (4 * k)) :
    t (4 * k) ≤ a (4 * k + 1) := by
  cases k with
  | zero =>
    rw [t0, d_zero]
    exact Nat.pos_of_ne_zero (ha.1 _ (by omega)).ne_zero
  | succ k =>
    rw [t0, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    obtain ⟨u, hsq, hodd, hu⟩ := odd_part (ha.1 (4 * (k + 1) + 1) (by omega))
    have hc : (d (2 * k + 1)).Coprime (a (4 * (k + 1) + 1)) := by
      apply Nat.coprime_of_dvd
      intro p hp hd
      refine forbid ha h hp (j := 4 * k + 2) (by omega) ?_ ?_
      · rw [t2]
        exact dvd_trans hd (Nat.dvd_mul_left _ _)
      · rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega, t3]
        exact hd
    have hdiv : u ∣ a (4 * (k + 1) + 1) := by
      rcases hu with hu | hu
      · rw [hu]
      · rw [hu]
        exact Nat.dvd_mul_left _ _
    have hle : d (2 * k + 1 + 1) ≤ u :=
      d_min_succ hsq hodd (fun j hj => not_seen ha h (by omega) hu) (hc.of_dvd_right hdiv)
    exact hle.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (ha.1 _ (by omega)).ne_zero) hdiv)

private lemma t_min_one {a : ℕ → ℕ} (ha : Valid a) (k : ℕ) (h : Prefix a (4 * k + 1)) :
    t (4 * k + 1) ≤ a (4 * k + 1 + 1) := by
  have hpos : 0 < a (4 * k + 1 + 1) := Nat.pos_of_ne_zero (ha.1 _ (by omega)).ne_zero
  have hdiv : d (2 * k) ∣ a (4 * k + 1 + 1) := by
    refine sq_dvd (d_sq _) (ne_of_gt hpos) fun p hp hd => ?_
    refine force ha h hp (j := 4 * k) rfl (by rwa [t0]) ?_
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega, t3]
      intro hprev
      have hc := d_coprime (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hc
      exact no_shared_prime hp hc hprev hd
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hq, hz, mul_zero] at hpos
    omega
  have hq1 : q ≠ 1 := by
    intro he
    apply ha.2.1 (4 * k + 1) (4 * k + 1 + 1) (by omega) (by omega) (by omega)
    rw [h (4 * k) (by omega), t0, hq, he, mul_one]
  rw [t1, hq, mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma t_min_two {a : ℕ → ℕ} (ha : Valid a) (k : ℕ) (h : Prefix a (4 * k + 2)) :
    t (4 * k + 2) ≤ a (4 * k + 2 + 1) := by
  have he : 2 ∣ a (4 * k + 2 + 1) := by
    refine force ha h Nat.prime_two (j := 4 * k + 1) rfl ?_ ?_
    · rw [t1]
      exact Nat.dvd_mul_right _ _
    · right
      rw [show 4 * k + 1 - 1 = 4 * k by omega, t0]
      exact d_odd _
  obtain ⟨u, hsq, hodd, hu⟩ := even_part (ha.1 _ (by omega)) he
  have hc : (d (2 * k)).Coprime u := by
    apply Nat.coprime_of_dvd
    intro p hp hd hdu
    have hv := forbid ha h hp (j := 4 * k) rfl (by rwa [t0]) (by
      rw [t1]
      exact dvd_trans hd (Nat.dvd_mul_left _ _))
    apply hv
    rw [hu]
    exact dvd_trans hdu (Nat.dvd_mul_left _ _)
  rw [t2, hu]
  apply Nat.mul_le_mul_left
  exact d_min_succ hsq hodd (fun j hj => not_seen ha h (by omega) (Or.inr hu)) hc

private lemma t_min_three {a : ℕ → ℕ} (ha : Valid a) (k : ℕ) (h : Prefix a (4 * k + 3)) :
    t (4 * k + 3) ≤ a (4 * k + 3 + 1) := by
  rw [t3]
  have hpos : 0 < a (4 * k + 3 + 1) := Nat.pos_of_ne_zero (ha.1 _ (by omega)).ne_zero
  apply Nat.le_of_dvd hpos
  refine sq_dvd (d_sq _) (ne_of_gt hpos) fun p hp hd => ?_
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact d_odd _ hd
  refine force ha h hp (j := 4 * k + 2) rfl ?_ ?_
  · rw [t2]
    exact dvd_trans hd (Nat.dvd_mul_left _ _)
  · right
    rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, prime_dvd_t hp hp2,
      show (4 * k + 1) / 2 = 2 * k by omega]
    exact fun hprev => no_shared_prime hp (d_coprime _) hprev hd

private lemma t_min {a : ℕ → ℕ} (ha : Valid a) (i : ℕ) (h : Prefix a i) :
    t i ≤ a (i + 1) := by
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, i = 4 * k ∨ i = 4 * k + 1 ∨ i = 4 * k + 2 ∨ i = 4 * k + 3 :=
    ⟨i / 4, by omega⟩
  · exact t_min_zero ha k h
  · exact t_min_one ha k h
  · exact t_min_two ha k h
  · exact t_min_three ha k h

private lemma least_eq {a : ℕ → ℕ} (ha : LexLeast a) : ∀ n, 1 ≤ n → a n = b n := by
  rcases ha.2 b b_valid with he | ⟨k, hk, hp, hlt⟩
  · exact he
  · exfalso
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have h : Prefix a i := by
      intro j hj
      rw [hp (j + 1) (by omega) (by omega), b_at]
    exact (not_le_of_gt (by simpa only [b_at] using hlt : a (i + 1) < t i))
      (t_min ha.1 i h)

private lemma b_surjective {m : ℕ} (hm : Squarefree m) : ∃ i, t i = m := by
  obtain ⟨u, hs, ho, he⟩ := odd_part hm
  obtain ⟨j, hj⟩ := odd_occurs hs ho
  rcases he with he | he
  · obtain ⟨i, _, hi⟩ := (pair_seen j).1
    exact ⟨i, hi.trans (hj.trans he.symm)⟩
  · obtain ⟨i, _, hi⟩ := (pair_seen j).2
    rw [hj] at hi
    exact ⟨i, hi.trans he.symm⟩

end Proof_S_oeis_a338444

theorem OMA.solution : type_of% @OMA.S_oeis_a338444.main := by
  intro a ha
  ext m
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ha.1.1 n hn
  · intro hm
    obtain ⟨i, hi⟩ := Proof_S_oeis_a338444.b_surjective hm
    refine ⟨i + 1, by simp, ?_⟩
    rw [Proof_S_oeis_a338444.least_eq ha (i + 1) (by omega), Proof_S_oeis_a338444.b_at]
    exact hi
