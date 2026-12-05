import OMAStatements.S_oeis_a372697

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/80649

namespace OMA.S_oeis_a280866

def needed (u v : ℕ) : ℕ := ∏ p ∈ v.primeFactors.filter (fun p => ¬ p ∣ u), p

abbrev State := ℕ × ℕ × Finset ℕ

def candidates (z : State) : Set ℕ := {x | 0 < x ∧ x ∉ z.2.2 ∧ needed z.1 z.2.1 ∣ x}

noncomputable def state : ℕ → State
  | 0 => (1,1,{1})
  | n+1 =>
    let z := state n
    let x := sInf (candidates z)
    (z.2.1,x,insert x z.2.2)

noncomputable def a (n : ℕ) : ℕ := (state n).2.1

end OMA.S_oeis_a280866

open OMA.S_oeis_a280866

private noncomputable abbrev seen (i : ℕ) := (state i).2.2
private noncomputable abbrev req (i : ℕ) := needed (state i).1 (a i)

private theorem need_pos (u v : ℕ) : 0 < needed u v := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

private theorem need_dvd (u v : ℕ) : needed u v ∣ v := by
  exact (Finset.prod_dvd_prod_of_subset _ v.primeFactors id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd v)

private theorem next_spec (i : ℕ) : IsLeast (candidates (state i)) (a (i+1)) := by
  have hn : (candidates (state i)).Nonempty := by
    let M := (seen i).sup id
    refine ⟨req i*(M+1), Nat.mul_pos (need_pos _ _) (Nat.succ_pos _), ?_, dvd_mul_right _ _⟩
    intro h
    have hu : req i*(M+1) ≤ M := Finset.le_sup (f := id) h
    have hl : M+1 ≤ req i*(M+1) := Nat.le_mul_of_pos_left _ (need_pos _ _)
    omega
  exact ⟨Nat.sInf_mem hn, fun _ hx => Nat.sInf_le hx⟩

private theorem pos (i : ℕ) : 0 < a i := by
  cases i with
  | zero => decide
  | succ i => exact (next_spec i).1.1

private theorem seen_mono : Monotone seen := by
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_insert _ _

private theorem mem_now (i : ℕ) : a i ∈ seen i := by
  cases i with
  | zero => exact Finset.mem_singleton_self _
  | succ i => exact Finset.mem_insert_self _ _

private theorem seen_witness {x i : ℕ} (h : x ∈ seen i) : ∃ j, a j = x := by
  induction i with
  | zero => exact ⟨0,(Finset.mem_singleton.mp h).symm⟩
  | succ i ih =>
    rcases Finset.mem_insert.mp h with he|ho
    · exact ⟨i+1,he.symm⟩
    · exact ih ho

private theorem distinct : Function.Injective a := by
  have sep {i j : ℕ} (hl : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro he
    exact (next_spec k).1.2.1 (he ▸ seen_mono (by omega : i ≤ k) (mem_now i))
  intro i j he
  rcases lt_trichotomy i j with hl|heq|hg
  · exact (sep hl he).elim
  · exact heq
  · exact (sep hg he.symm).elim

private theorem escapes (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  have h := (Filter.tendsto_atTop.1 distinct.nat_tendsto_atTop) (B+1)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  exact ⟨N,fun i hi => hN i hi⟩

private theorem new_prime (N : ℕ) :
    ∃ i ≥ N, ∃ p : ℕ, p.Prime ∧ p ∣ a (i+1) ∧ ∀ y ∈ seen i, ¬ p ∣ y := by
  classical
  by_contra! noNew
  let M := (seen N).sup id
  have bounded (j : ℕ) : ∀ x ∈ seen (N+j), ∀ p : ℕ, p.Prime → p ∣ x → p ≤ M := by
    induction j with
    | zero =>
      intro x hx p _ hp
      obtain ⟨t,ht⟩ := seen_witness hx
      exact (Nat.le_of_dvd (ht ▸ pos t) hp).trans (Finset.le_sup (f := id) hx)
    | succ j ih =>
      intro x hx p hprime hp
      rcases Finset.mem_insert.mp hx with he|ho
      · change x = a (N+j+1) at he
        obtain ⟨y,hy,hd⟩ := noNew (N+j) (by omega) p hprime (he ▸ hp)
        exact ih y hy p hprime hd
      · exact ih x ho p hprime hp
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (M+1)
  let s := Finset.Icc 1 M
  let B := ∏ d ∈ s, d
  have hB : 0 < B := Finset.prod_pos fun d hd => (Finset.mem_Icc.mp hd).1
  obtain ⟨K,hK⟩ := escapes (B*q)
  let i := N+K
  have bd := bounded K
  have sub : ((a i).primeFactors.filter (fun p => ¬ p ∣ (state i).1)) ⊆ s := by
    intro p hp
    have h := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Icc.mpr ⟨h.1.pos,bd _ (mem_now i) _ h.1 h.2.1⟩
  have hr : req i ≤ B := Nat.le_of_dvd hB (Finset.prod_dvd_prod_of_subset _ s id sub)
  have fresh : req i*q ∉ seen i := by
    intro hx
    have := bd _ hx q hqp (dvd_mul_left _ _)
    omega
  have low := (next_spec i).2 (show req i*q ∈ candidates (state i) from
    ⟨Nat.mul_pos (need_pos _ _) hqp.pos,fresh,dvd_mul_right _ _⟩)
  have high := hK (i+1) (by dsimp [i]; omega)
  exact (Nat.not_le_of_gt high) (low.trans (Nat.mul_le_mul_right q hr))

private theorem req_after {i p : ℕ} (hp : p.Prime) (hnew : ¬ p ∣ a i)
    (he : a (i+1) = req i*p) : req (i+1) = p := by
  change needed (a i) (a (i+1)) = p
  have hn := pos (i+1)
  have hs : (a (i+1)).primeFactors.filter (fun d => ¬ d ∣ a i) = {p} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hn), Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd,hdv⟩,hno⟩
      rw [he] at hdv
      rcases hd.dvd_mul.mp hdv with h|h
      · exact (hno (h.trans (need_dvd _ _))).elim
      · exact ((Nat.dvd_prime hp).mp h).resolve_left hd.ne_one
    · rintro rfl
      exact ⟨⟨hp, he ▸ dvd_mul_left _ _⟩,hnew⟩
  simp [needed,hs]

private theorem free_after {i : ℕ} (h : a (i+1) ∣ a i) : req (i+1) = 1 := by
  change needed (a i) (a (i+1)) = 1
  have hs : (a (i+1)).primeFactors.filter (fun p => ¬ p ∣ a i) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp
    exact not_not.mpr ((Nat.mem_primeFactors.mp hp).2.1.trans h)
  simp [needed,hs]

theorem source_perm : Function.Injective a ∧ Set.range a = {x : ℕ | 0 < x} := by
  refine ⟨distinct,Set.ext fun m => ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    exact pos i
  · intro hm
    change 0 < m at hm
    by_contra miss
    obtain ⟨N,hN⟩ := escapes m
    have never_free {i : ℕ} (hi : N ≤ i) : req i ≠ 1 := by
      intro h
      have hm' : m ∉ seen i := fun hx => miss (seen_witness hx)
      have low := (next_spec i).2 (show m ∈ candidates (state i) from ⟨hm,hm',(show req i ∣ m by rw [h]; exact one_dvd m)⟩)
      exact (Nat.not_le_of_gt (hN (i+1) (by omega))) low
    obtain ⟨i,hi,p,hp,hd,fresh⟩ := new_prime N
    have hnew := fresh _ (mem_now i)
    have hx := (next_spec i).1.2.2
    have hR : ¬ p ∣ req i := fun h => hnew (h.trans (need_dvd _ _))
    have hdiv := (hp.coprime_iff_not_dvd.mpr hR).symm.mul_dvd_of_dvd_of_dvd hx hd
    have cand : req i*p ∈ candidates (state i) :=
      ⟨Nat.mul_pos (need_pos _ _) hp.pos,fun h => fresh _ h (dvd_mul_left _ _),dvd_mul_right _ _⟩
    have he := le_antisymm ((next_spec i).2 cand) (Nat.le_of_dvd (pos _) hdiv)
    have hreq := req_after hp hnew he
    have hbig : p < a (i+1) := by
      have hpos : 0 < req i := need_pos (state i).1 (a i)
      have hgt : 1 < req i := by have := never_free hi; omega
      simpa [he] using Nat.mul_lt_mul_of_pos_right hgt hp.pos
    have pmiss : p ∉ seen (i+1) := by
      intro h
      rcases Finset.mem_insert.mp h with heq|hm'
      · exact (Nat.ne_of_lt hbig) heq
      · exact fresh p hm' (dvd_refl _)
    have hnext := (next_spec (i+1)).2 (show p ∈ candidates (state (i+1)) from
      ⟨hp.pos,pmiss,(show req (i+1) ∣ p by rw [hreq])⟩)
    have ep : a (i+1+1) = p := by
      apply le_antisymm hnext
      have h := (next_spec (i+1)).1.2.2
      change req (i+1) ∣ a (i+1+1) at h
      exact Nat.le_of_dvd (pos _) (hreq ▸ h)
    exact never_free (i := i+1+1) (by omega) (free_after (i := i+1) (ep ▸ hd))

namespace Bridge
open OMA.S_oeis_a280866
abbrev V := OMA.S_oeis_a372697.Valid

theorem seen_exact (i x : ℕ) : x ∈ seen i ↔ ∃ j, j ≤ i ∧ a j = x := by
  induction i with
  | zero => simp [seen, state, a, eq_comm]
  | succ i ih =>
    change x ∈ insert (a (i+1)) (seen i) ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨j,hj,hx⟩)
      · exact ⟨i+1, by omega, h.symm⟩
      · exact ⟨j, by omega, hx⟩
    · rintro ⟨j,hj,hx⟩
      by_cases h : j = i+1
      · left; simpa [h] using hx.symm
      · right; exact ⟨j, by omega, hx⟩

theorem prev_state (i : ℕ) : (state (i+1)).1 = a i := by rfl

theorem need_of_valid (b : ℕ → ℕ) (hb : V b) (i : ℕ)
    (he : ∀ j ≤ i, b j = a j) : req i ∣ b (i+1) := by
  have hn : 0 < b (i+1) := hb.1 _
  have sub : ((a i).primeFactors.filter (fun p => ¬ p ∣ (state i).1)) ⊆ (b (i+1)).primeFactors := by
    intro p hp
    obtain ⟨hmem, hprev⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hmem
    apply Nat.mem_primeFactors.mpr
    refine ⟨hprime, ?_, Nat.ne_of_gt hn⟩
    have hbi : p ∣ b i := by rw [he i (by omega)]; exact hdiv
    apply hb.2.2 p hprime i hbi
    cases i with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      have hstate : (state (k+1)).1 = a k := prev_state k
      rw [hstate] at hprev
      simpa [he k (by omega)] using hprev
  exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)

theorem greedy_step (b : ℕ → ℕ) (hb : V b) (i : ℕ)
    (he : ∀ j ≤ i, b j = a j) : a (i+1) ≤ b (i+1) := by
  apply (next_spec i).2
  refine ⟨hb.1 _, ?_, need_of_valid b hb i he⟩
  intro hm
  obtain ⟨j,hj,hx⟩ := (seen_exact i _).mp hm
  have heq : b j = b (i+1) := (he j hj).trans hx
  have := hb.2.1 heq
  omega

end Bridge

namespace Bridge
open OMA.S_oeis_a280866

theorem same_as_greedy (b : ℕ → ℕ) (hb : OMA.S_oeis_a372697.LexLeast b)
    (valid_a : OMA.S_oeis_a372697.Valid a) : b = a := by
  classical
  by_contra h
  have hdiff : ∃ n, b n ≠ a n := by
    by_contra he
    push_neg at he
    exact h (funext he)
  let n := Nat.find hdiff
  have hneq : b n ≠ a n := Nat.find_spec hdiff
  have hprior : ∀ i < n, b i = a i := by
    intro i hi
    exact not_not.mp (Nat.find_min hdiff hi)
  have hle : a n ≤ b n := by
    by_cases hn : n = 0
    · rw [hn]; change 1 ≤ b 0; exact hb.1.1 0
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hi]
      apply greedy_step b hb.1 i
      intro j hj
      apply hprior j
      rw [hi]; omega
  have hlt : a n < b n := lt_of_le_of_ne hle (Ne.symm hneq)
  exact hb.2 ⟨a, valid_a, n, fun i hi => (hprior i hi).symm, hlt⟩

end Bridge

theorem greedy_valid : OMA.S_oeis_a372697.Valid a := by
  refine ⟨pos, distinct, ?_⟩
  intro p hp i hdiv hstart
  by_cases hi : i = 0
  · subst i
    have h : a 0 = 1 := by rfl
    rw [h] at hdiv
    exact (hp.not_dvd_one hdiv).elim
  · have hprev : (state i).1 = a (i-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [state, a]
    have hnot : ¬ p ∣ (state i).1 := by
      rw [hprev]
      exact hstart.resolve_left hi
    have hm : p ∈ (a i).primeFactors.filter (fun q => ¬ q ∣ (state i).1) := by
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, (pos i).ne'⟩,hnot⟩
    have hreq : p ∣ req i := Finset.dvd_prod_of_mem id hm
    exact hreq.trans (next_spec i).1.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a372697.main := by
  intro b hb n
  have he : b = OMA.S_oeis_a280866.a := Bridge.same_as_greedy b hb greedy_valid
  rw [he]
  have hp : 0 < OMA.S_oeis_a372697.A019565 n := by
    unfold OMA.S_oeis_a372697.A019565
    apply Finset.prod_pos
    intro k hk
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
  have hmem : OMA.S_oeis_a372697.A019565 n ∈ Set.range OMA.S_oeis_a280866.a := by
    rw [source_perm.2]
    exact hp
  exact hmem
