import OMAStatements.S_oeis_a330731

/-!
# A330731: recurrence of all binary words and quantitative normality

Aresh Pourkavoos proposed this frequency-based rule. The disjunctivity
result for the related last-follower Ehrenfeucht–Mycielski sequence is
described in Klaus Sutner, The Ehrenfeucht–Mycielski Sequence (2003).
The comparison below uses the exact counts and tie rule of A330731.
Credit: @jh005479-sudo.
-/

namespace ParallelA330731

open OMA.S_oeis_a330731 Filter

theorem binary_word_facts :
    let _Occurs (u : List ℕ) (i : ℕ) : Prop :=
      ∀ j < u.length, a (i+j) = u.getD j 0
    let _context (u : List ℕ) (T i : ℕ) : Fin (T+u.length) → Fin 2 :=
      fun j => Fin.ofNat 2 (a (i-T+j.val))
    let _fraction (u : List ℕ) (N : ℕ) : ℝ :=
      (occ (u++[0]) N : ℝ) / occ u N
    (∀ (u : List ℕ) (T N d : ℕ), d < 2 → (∀ i, T ≤ i → i ≤ N → (∀ j < u.length, a (i+j) = u.getD j 0) → a (i+u.length) ≠ d) →
      ((Finset.Icc T N).filter (fun i => ∀ j < u.length, a (i+j) = u.getD j 0)).card ≤ 2^(T+u.length)) ∧
    (∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∀ T, ∃ i ≥ T, ∀ j < u.length, a (i+j) = u.getD j 0) ∧
    (∀ u : List ℕ, (∀ x ∈ u, x < 2) → Tendsto (occ u) atTop atTop) ∧
    (let B : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun k prev => Nat.rec 0 (fun _ t => prev (t + 2^(t+k) + 1) + 1))
     ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∀ j, j ≤ occ u (B u.length j)) ∧
    ((∀ u : List ℕ, (∀ x ∈ u, x < 2) → Tendsto (fun N : ℕ => (occ (u++[0]) N : ℝ) / occ u N) atTop (nhds (1/2))) ↔ type_of% @OMA.S_oeis_a330731.main) := by
  intro Occurs context fraction
  have tab_len (n : ℕ) : (tab n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [tab, ih]

  have digit_eq (n : ℕ) : a n = next (tab n) := by
    simp [a, tab, List.getD_eq_getElem?_getD, tab_len]

  have digit_lt (n : ℕ) : a n < 2 := by
    rw [digit_eq]
    dsimp only [next]
    split <;> decide

  have tab_digit (n i : ℕ) (h : i < n) :
      (tab n)[i]'(by simpa [tab_len] using h) = a i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hi : i < n
      · simpa only [tab, List.getElem_append_left (by simpa [tab_len] using hi : i < (tab n).length)] using ih hi
      · have he : i = n := by omega
        subst i
        simp [tab, List.getElem_append_right, tab_len, digit_eq]

  have freq_pos {n L d : ℕ} (hL : L ≤ n) :
      0 < freq (tab n) L d ↔
      ∃ i, i + L < n ∧ a (i+L) = d ∧ ∀ j < L, a (i+j) = a (n-L+j) := by
    rw [freq, Finset.card_pos]
    simp only [Finset.filter_nonempty_iff, Finset.mem_range, tab_len]
    constructor
    · rintro ⟨i, hi, he, hd⟩
      have hi' : i+L<n := by omega
      refine ⟨i, hi', ?_, ?_⟩
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [tab_len] using hi' : i+L < (tab n).length), tab_digit n (i+L) (by omega)] using hd
      · intro j hj
        have hv := congrArg (fun s : List ℕ => s[j]?) he
        simp only [List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte] at hv
        simpa [List.getElem?_eq_getElem (by rw [tab_len]; omega : i+j < (tab n).length),
          List.getElem?_eq_getElem (by rw [tab_len]; omega : n-L+j < (tab n).length), tab_digit n (i+j) (by omega), tab_digit n (n-L+j) (by omega)] using hv
    · rintro ⟨i, hi, hd, he⟩
      refine ⟨i, by omega, ?_, ?_⟩
      · apply List.ext_getElem
        · simp [tab_len]; omega
        · intro j hj hk
          have hj' : j < L := by simp [tab_len] at hj; omega
          simpa [List.getElem_drop, List.getElem_take, tab_digit n (i+j) (by omega), tab_digit n (n-L+j) (by omega)] using he j hj'
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [tab_len] using hi : i+L < (tab n).length), tab_digit n (i+L) (by omega)] using hd

  have force_pair (u : List ℕ) {d T p q : ℕ} (hd : d < 2)
      (hp : T ≤ p) (hpq : p < q) (hq : Occurs u q)
      (hc : context u T p = context u T q) :
      ∃ i, T ≤ i ∧ i ≤ q ∧ Occurs u i ∧ a (i+u.length) = d := by
    by_contra! absent
    let k := u.length
    let n := q + k
    let L := T + k
    have hLn : L ≤ n := by dsimp [L,n]; omega
    let F (K b : ℕ) := freq (tab n) K b
    have no_d (K : ℕ) (hLK : L ≤ K) (hKn : K ≤ n) : F K d = 0 := by
      by_contra! hn
      obtain ⟨r, hr, hb, hm⟩ := (freq_pos hKn).mp (by omega : 0 < F K d)
      let i := r + (K-k)
      have hTK : T + k ≤ K := hLK
      have hiT : T ≤ i := by dsimp [i]; omega
      have hiq : i ≤ q := by dsimp [i]; dsimp [n] at hr hKn; omega
      apply absent i hiT hiq
      · intro j hj
        have hjk : j < k := hj
        have hv := hm (K-k+j) (by omega)
        have he : n-K + (K-k+j) = q+j := by dsimp [n] at *; omega
        rw [he, ← Nat.add_assoc] at hv
        exact hv.trans (hq j hj)
      · have he : i+k = r+K := by dsimp [i]; omega
        change a (i+k) = d
        simpa only [he] using hb
    let b := a (p+k)
    have hb : b < 2 := digit_lt _
    have old : 0 < F L b := by
      apply (freq_pos hLn).mpr
      refine ⟨p-T, ?_, ?_, ?_⟩
      · dsimp [L,n]; omega
      · have he : p-T+L = p+k := by dsimp [L]; omega
        change a (p-T+L) = a (p+k)
        rw [he]
      · intro j hj
        have he := congrArg Fin.val (congrFun hc (⟨j, hj⟩ : Fin (T+u.length)))
        have hidx : n-L = q-T := by dsimp [n,L]; omega
        simpa [context, hidx, Nat.mod_eq_of_lt (digit_lt _)] using he
    have hlz := no_d L le_rfl hLn
    have hbd : b ≠ d := by intro he; rw [he] at old; omega
    have uneven : F L 0 ≠ F L 1 := by
      rcases (by omega : b = 0 ∧ d = 1 ∨ b = 1 ∧ d = 0) with ⟨hb0, hd1⟩ | ⟨hb0, hd1⟩ <;> rw [hb0] at old <;> rw [hd1] at hlz <;> omega
    let K := Nat.findGreatest (fun t => F t 0 ≠ F t 1) n
    have hLK : L ≤ K := Nat.le_findGreatest hLn uneven
    have hKn : K ≤ n := Nat.findGreatest_le n
    have unequal : F K 0 ≠ F K 1 := Nat.findGreatest_spec (P := fun t => F t 0 ≠ F t 1) hLn uneven
    have hz := no_d K hLK hKn
    have step : a n = if F K 1 < F K 0 then 1 else 0 := by
      simp only [digit_eq, next, tab_len, F, K]
    apply absent q (by omega) le_rfl hq
    change a n = d
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · rw [step, if_neg (by omega)]
    · rw [step, if_pos (by omega)]

  have forced_gap (u : List ℕ) {T N d : ℕ} (hd : d < 2)
      (h : ∀ i, T ≤ i → i ≤ N → Occurs u i → a (i+u.length) ≠ d) :
      ((Finset.Icc T N).filter (fun i => ∀ j < u.length, a (i+j) = u.getD j 0)).card ≤ 2 ^ (T+u.length) := by
    classical
    let S := (Finset.Icc T N).filter (fun i => ∀ j < u.length, a (i+j) = u.getD j 0)
    have inj : Set.InjOn (context u T) (S : Set ℕ) := by
      intro p hp q hq hc
      have hp' : (T ≤ p ∧ p ≤ N) ∧ Occurs u p := by simpa [S,Occurs] using hp
      have hq' : (T ≤ q ∧ q ≤ N) ∧ Occurs u q := by simpa [S,Occurs] using hq
      rcases lt_trichotomy p q with hpq | hpq | hqp
      · obtain ⟨i,hiT,hiq,hu,hbit⟩ := force_pair u hd hp'.1.1 hpq hq'.2 hc
        exact False.elim (h i hiT (hiq.trans hq'.1.2) hu hbit)
      · exact hpq
      · obtain ⟨i,hiT,hip,hu,hbit⟩ := force_pair u hd hq'.1.1 hqp hp'.2 hc.symm
        exact False.elim (h i hiT (hip.trans hp'.1.2) hu hbit)
    have hh := Finset.card_le_card_of_injOn (s := S) (t := Finset.univ) (context u T)
        (fun _ _ => Finset.mem_univ _) inj
    simpa [S] using hh

  have extend (u : List ℕ) {d : ℕ} (hd : d < 2)
      (h : ∀ T, ∃ i ≥ T, Occurs u i) :
      ∀ T, ∃ i ≥ T, Occurs u i ∧ a (i+u.length) = d := by
    intro T
    let S := {i : ℕ | T ≤ i ∧ Occurs u i}
    have hi : S.Infinite := by
      apply Set.infinite_iff_exists_gt.mpr
      intro b
      obtain ⟨i, hi, hui⟩ := h (max T (b+1))
      exact ⟨i, ⟨by omega,hui⟩, by omega⟩
    obtain ⟨p,hp,q,hq,hne,hc⟩ := hi.exists_ne_map_eq_of_mapsTo
        (f := context u T) (t := Set.univ) (fun _ _ => Set.mem_univ _) Set.finite_univ
    obtain ⟨i,hiT,_,hu,hbit⟩ := (show ∃ i, T ≤ i ∧ i ≤ max p q ∧ Occurs u i ∧ a (i+u.length) = d by
      rcases lt_or_gt_of_ne hne with hpq | hqp
      · rw [max_eq_right hpq.le]
        exact force_pair u hd hp.1 hpq hq.2 hc
      · rw [max_eq_left hqp.le]
        exact force_pair u hd hq.1 hqp hp.2 hc.symm)
    exact ⟨i,hiT,hu,hbit⟩

  have all_recur (u : List ℕ) (hu : ∀ x ∈ u, x < 2) : ∀ T, ∃ i ≥ T, Occurs u i := by
    induction u using List.reverseRecOn with
    | nil => intro T; exact ⟨T,le_rfl,by simp [Occurs]⟩
    | append_singleton u d ih =>
      have hb : d < 2 := hu d (by simp)
      have hu' := ih (fun x hx => hu x (by simp [hx]))
      intro T
      obtain ⟨i,hi,hmatch,hnext⟩ := extend u hb hu' T
      refine ⟨i,hi,?_⟩
      intro j hj
      by_cases hju : j < u.length
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hju] using hmatch j hju
      · have he : j = u.length := by simp at hj; omega
        subst j
        simpa [List.getD_eq_getElem?_getD] using hnext

  have occ_count_diverges (u : List ℕ) (hu : ∀ x ∈ u, x < 2) :
      Tendsto (occ u) atTop atTop := by
    have mono : Monotone (occ u) := by
      intro i j hij
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      exact Finset.range_mono hij
    apply mono.tendsto_atTop_atTop
    intro b
    induction b with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨i, hi, hui⟩ := all_recur u hu N
      have he : occ u (i+1) = occ u i + 1 := by
        have hh : ∀ j < u.length, a (i+j)=u.getD j 0 := hui
        simp only [occ, Finset.range_add_one, Finset.filter_insert, if_pos hh]
        rw [Finset.card_insert_of_notMem]
        simp
      exact ⟨i+1, he ▸ Nat.succ_le_succ (hN.trans (mono hi))⟩

  have occurs_snoc (u : List ℕ) (b i : ℕ) :
      Occurs (u++[b]) i ↔ Occurs u i ∧ a (i+u.length) = b := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro j hj
        have hh := h j (by simp; omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hj] using hh
      · simpa [List.getD_eq_getElem?_getD] using h u.length (by simp)
    · rintro ⟨h, hb⟩ j hj
      by_cases hju : j < u.length
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_append, hju] using h j hju
      · have he : j = u.length := by simp at hj; omega
        subst j
        simpa [List.getD_eq_getElem?_getD] using hb

  have count_split (u : List ℕ) (N : ℕ) :
      occ (u++[0]) N + occ (u++[1]) N = occ u N := by
    classical
    let s := (Finset.range N).filter (fun i => ∀ j < u.length, a (i+j) = u.getD j 0)
    have eq0 : (s.filter (fun i => a (i+u.length) = 0)).card = occ (u++[0]) N := by
      apply congrArg Finset.card
      ext i
      simp only [s,Finset.mem_filter,Finset.mem_range]
      change (i<N ∧ Occurs u i) ∧ a (i+u.length) = 0 ↔ i<N ∧ Occurs (u++[0]) i
      rw [occurs_snoc]
      tauto
    have eq1 : (s.filter (fun i => ¬a (i+u.length) = 0)).card = occ (u++[1]) N := by
      apply congrArg Finset.card
      ext i
      simp only [s,Finset.mem_filter,Finset.mem_range]
      change (i<N ∧ Occurs u i) ∧ a (i+u.length) ≠ 0 ↔ i<N ∧ Occurs (u++[1]) i
      rw [occurs_snoc]
      have hv := digit_lt (i+u.length)
      have hb : a (i+u.length) ≠ 0 ↔ a (i+u.length) = 1 := by omega
      rw [hb]
      tauto
    rw [← eq0, ← eq1]
    apply Finset.card_filter_add_card_filter_not

  have normal_of_fair
      (fair : ∀ u : List ℕ, (∀ x ∈ u, x < 2) →
        Tendsto (fraction u) atTop (nhds (1/2))) :
      type_of% @OMA.S_oeis_a330731.main := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro _
      have he : (fun N : ℕ => (occ [] N : ℝ)/N) =ᶠ[atTop] fun _ => 1 := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        simp [occ, Nat.ne_of_gt (by omega : 0 < N)]
      simpa using tendsto_const_nhds.congr' he.symm
    | append_singleton u b ih =>
      intro hub
      have hu : ∀ x ∈ u, x < 2 := fun x hx => hub x (by simp [hx])
      have hb : b < 2 := hub b (by simp)
      have hfair := fair u hu
      have hr := ih hu
      have pos := (occ_count_diverges u hu).eventually (eventually_ge_atTop 1)
      have hz : Tendsto (fun N : ℕ => (occ (u++[0]) N : ℝ)/N) atTop
          (nhds ((1/2 : ℝ) * (1/2^u.length))) := by
        apply (hfair.mul hr).congr'
        filter_upwards [pos] with N hN
        change ((occ (u++[0]) N : ℝ)/occ u N) * ((occ u N : ℝ)/N) = _
        have hn : (occ u N : ℝ) ≠ 0 := by exact_mod_cast (by omega : occ u N ≠ 0)
        field_simp [hn]
      have hl : (1/2 : ℝ)*(1/2^u.length) = 1/2^(u++[b]).length := by
        simp [pow_succ]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simpa only [← hl] using hz
      · have hd : (1/2^u.length : ℝ) - (1/2)*(1/2^u.length) = 1/2^(u++[1]).length := by
          rw [← hl]; ring
        rw [← hd]
        apply (hr.sub hz).congr'
        filter_upwards with N
        have hsum : (occ (u++[0]) N : ℝ) + occ (u++[1]) N = occ u N := by exact_mod_cast count_split u N
        change (occ u N : ℝ)/N - (occ (u++[0]) N : ℝ)/N = _
        rw [← hsum, add_div]
        ring

  have fair_of_normal (hnormal : type_of% @OMA.S_oeis_a330731.main)
      (u : List ℕ) (hu : ∀ x ∈ u, x < 2) : Tendsto (fraction u) atTop (nhds (1/2)) := by
    have hnum := hnormal (u++[0]) (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hu x hx
      · simp at hx; omega)
    have hden := hnormal u hu
    have hh := hnum.div hden (by positivity)
    have he : (1/2^(u++[0]).length : ℝ) / (1/2^u.length) = 1/2 := by
      simp [pow_succ]
    rw [he] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    change ((occ (u++[0]) N : ℝ)/N)/((occ u N : ℝ)/N) = _
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [fraction, div_div_div_cancel_right₀ hne]

  have uniform_cover (B : ℕ → ℕ → ℕ) (h0 : ∀ j, B 0 j = j)
      (hz : ∀ k, B (k+1) 0 = 0)
      (hs : ∀ k j, B (k+1) (j+1) = B k (B (k+1) j + 2^(B (k+1) j+k) + 1) + 1)
      (u : List ℕ) (hu : ∀ x ∈ u, x < 2) : ∀ j, j ≤ occ u (B u.length j) := by
    induction u using List.reverseRecOn with
    | nil =>
      intro j
      simp [occ,h0]
    | append_singleton u d ih =>
      have hd : d < 2 := hu d (by simp)
      have hu' : ∀ x ∈ u, x < 2 := fun x hx => hu x (by simp [hx])
      have hrec := ih hu'
      have hlen : (u++[d]).length = u.length + 1 := by simp
      rw [hlen]
      intro j
      induction j with
      | zero => rw [hz]; omega
      | succ j hj =>
        let T := B (u.length+1) j
        let K := T + 2^(T+u.length) + 1
        let N := B u.length K
        have hN : K ≤ occ u N := hrec K
        have ex : ∃ i, T ≤ i ∧ i ≤ N ∧ Occurs u i ∧ a (i+u.length)=d := by
          by_contra! missing
          have hg := forced_gap u hd missing
          let W (i : ℕ) := ∀ j < u.length, a (i+j) = u.getD j 0
          have sub : (Finset.range N).filter W ⊆
              Finset.range T ∪ ((Finset.Icc T N).filter W) := by
            intro i hi
            simp only [Finset.mem_filter,Finset.mem_range] at hi
            simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
            by_cases hb : i < T
            · exact Or.inl hb
            · exact Or.inr ⟨⟨by omega,by omega⟩, hi.2⟩
          have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
          rw [Finset.card_range] at card
          change occ u N ≤ T + ((Finset.Icc T N).filter W).card at card
          change ((Finset.Icc T N).filter W).card ≤ 2^(T+u.length) at hg
          dsimp [K] at hN
          omega
        obtain ⟨i, hiT, hiN, hui, hbit⟩ := ex
        let w := u++[d]
        have hm : Monotone (occ w) := by
          intro a b h
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
        have hw := (occurs_snoc u d i).mpr ⟨hui,hbit⟩
        have step : occ w (i+1) = occ w i + 1 := by
          have hh : ∀ j < w.length, a (i+j)=w.getD j 0 := hw
          simp only [occ, Finset.range_add_one, Finset.filter_insert, if_pos hh]
          rw [Finset.card_insert_of_notMem]
          simp
        rw [hs]
        change j+1 ≤ occ w (N+1)
        have hstart : j ≤ occ w T := hj
        have hmid := hstart.trans (hm hiT)
        exact le_trans (by omega : j+1 ≤ occ w (i+1)) (hm (by omega))
  exact ⟨fun u T N d hd => @forced_gap u T N d hd, all_recur, occ_count_diverges, by intro B; exact uniform_cover B (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl), ⟨normal_of_fair, fair_of_normal⟩⟩

theorem finite_gap_bound :
    ∀ (u : List ℕ) (T N d : ℕ), d < 2 → (∀ i, T ≤ i → i ≤ N → (∀ j < u.length, a (i+j) = u.getD j 0) → a (i+u.length) ≠ d) →
      ((Finset.Icc T N).filter (fun i => ∀ j < u.length, a (i+j) = u.getD j 0)).card ≤ 2^(T+u.length) :=
  binary_word_facts.1

theorem every_block_recurs :
    ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∀ T, ∃ i ≥ T, ∀ j < u.length, a (i+j) = u.getD j 0 :=
  binary_word_facts.2.1

theorem block_counts_diverge :
    ∀ u : List ℕ, (∀ x ∈ u, x < 2) → Tendsto (occ u) atTop atTop :=
  binary_word_facts.2.2.1

theorem uniform_cover_time :
    let B : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun k prev => Nat.rec 0 (fun _ t => prev (t + 2^(t+k) + 1) + 1))
     ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∀ j, j ≤ occ u (B u.length j) :=
  binary_word_facts.2.2.2.1

theorem fair_iff_normal :
    (∀ u : List ℕ, (∀ x ∈ u, x < 2) → Tendsto (fun N : ℕ => (occ (u++[0]) N : ℝ) / occ u N) atTop (nhds (1/2))) ↔ type_of% @OMA.S_oeis_a330731.main :=
  binary_word_facts.2.2.2.2

end ParallelA330731

namespace OMA.R_oeis_a330731_R1

open OMA.S_oeis_a330731 Filter ParallelA330731

/-- Stabilization of the proportion of visits to a given context followed by zero. -/
def H1 : Prop :=
  ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∃ c : ℝ,
    Tendsto (fun N : ℕ => (occ (u++[0]) N : ℝ) / occ u N) atTop (nhds c)

/-- Every context admits samples with arbitrarily many visits along which its followers balance. -/
def H2 : Prop :=
  ∀ u : List ℕ, (∀ x ∈ u, x < 2) → ∃ f : ℕ → ℕ,
    Tendsto (fun j => occ u (f j)) atTop atTop ∧
    Tendsto (fun j => (occ (u++[0]) (f j) : ℝ) / occ u (f j)) atTop (nhds (1/2))

theorem necessary (h : type_of% @OMA.S_oeis_a330731.main) : H1 ∧ H2 := by
  constructor
  · intro u hu
    exact ⟨1/2, (fair_iff_normal.mpr h) u hu⟩
  · intro u hu
    exact ⟨id, block_counts_diverge u hu, (fair_iff_normal.mpr h) u hu⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330731.main := by
  intro stable samples
  apply fair_iff_normal.mp
  intro u hu
  obtain ⟨c, hc⟩ := stable u hu
  obtain ⟨f,hcount,hhalf⟩ := samples u hu
  have hbound (j : ℕ) : occ u (f j) ≤ f j := by
    simpa [occ] using Finset.card_filter_le (Finset.range (f j)) (fun i => ∀ k < u.length, a (i+k) = u.getD k 0)
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono hbound hcount
  have he : c = 1/2 := tendsto_nhds_unique (hc.comp hf) hhalf
  simpa only [he] using hc

end OMA.R_oeis_a330731_R1
