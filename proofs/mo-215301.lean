import OMAStatements.S_mo_215301

/-! STATUS: NEW
For every positive integer there is a finite set of distinct positive unit
fractions with that total and no proper positive integer subsum.
Source: https://mathoverflow.net/questions/215301
The poser's example handles total two. Adam Przeździecki's construction in
MO 209958 permits repetitions. Here a single denominator joins an initial
segment of odd primes. The connecting denominator has a precursor in
pallab1234’s construction. B. M. Stewart’s binary remainder method
(1954) fills the remaining fraction while preserving coprimality.
Credit: @Mapika. -/

open Finset

namespace R

abbrev g (S : Finset ℕ) : ℚ := ∑ k ∈ S, 1 / (k : ℚ)

lemma A {k : ℕ} (hk : 0 < k) : (1 / (k : ℚ)).den = k := by
  rw [one_div, Rat.den_inv_of_ne_zero (by exact_mod_cast hk.ne')]
  simp

lemma I {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hs : ∀ k ∈ S, 0 < k ∧ ¬p ∣ k) : ¬p ∣ (g S).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [g] using hp.not_dvd_one
  | @insert k S hk ih =>
    rw [g, sum_insert hk]
    intro h
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
    · rw [A (hs k (mem_insert_self ..)).1] at h
      exact (hs k (mem_insert_self ..)).2 h
    · exact ih (fun j hj => hs j (mem_insert_of_mem hj)) h

lemma O {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hm : p ∈ S)
    (hs : ∀ k ∈ S, k ≠ p → 0 < k ∧ ¬p ∣ k) : p ∣ (g S).den := by
  classical
  by_contra h
  have hc := I hp (S.erase p) (fun k hk => hs k (mem_erase.mp hk).2 (mem_erase.mp hk).1)
  have he : 1 / (p : ℚ) = g S - g (S.erase p) := by
    have := Finset.add_sum_erase S (fun k : ℕ => 1/(k:ℚ)) hm
    unfold g
    linarith
  have hd := Rat.sub_den_dvd (g S) (g (S.erase p))
  rw [← he, A hp.pos] at hd
  exact (hp.dvd_mul.mp hd).elim h hc

def l (N : ℕ) := (range N).filter (fun p => p.Prime ∧ 2 < p)

lemma B (N : ℕ) :
    g (l (N+1)) = g (l N) + (if N.Prime ∧ 2 < N then 1/(N:ℚ) else 0) := by
  classical
  simp [l, g, Finset.sum_filter, Finset.sum_range_succ]

lemma o (n : ℕ) : ∃ N, (n:ℚ)-1 < g (l N) := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := (n:ℝ)+1) (fun i => Set.indicator_nonneg (fun _ _ => by positivity) _)
  intro N
  have q3 : (∑ p ∈ l N, 1/(p:ℝ)) ≤ (n:ℝ)-1 := by
    have hh := h N
    unfold g at hh
    have hr := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hr
    exact hr
  have he : ∀ i : ℕ, Set.indicator {p : ℕ | p.Prime} (fun p => (1:ℝ)/p) i =
      (if i.Prime ∧ 2 < i then 1/(i:ℝ) else 0) +
      (if i = 2 then 1/(2:ℝ) else 0) := by
    intro i
    by_cases hp : i.Prime
    · by_cases h2 : i = 2
      · subst i; norm_num [Set.indicator]
      · have hh : 2 < i := lt_of_le_of_ne hp.two_le (Ne.symm h2)
        simp [Set.indicator, hp, hh, h2]
    · have h2 : i ≠ 2 := fun e => hp (e ▸ Nat.prime_two)
      simp [Set.indicator, hp, h2]
  simp_rw [he, sum_add_distrib]
  simp only [l, sum_filter] at q3
  have Q : (∑ x ∈ range N, if x = 2 then 1/(2:ℝ) else 0) ≤ 1 := by
    simp only [sum_ite_eq', Finset.mem_range]
    split <;> norm_num
  linarith

lemma E (n : ℕ) (hn : 0 < n) :
    ∃ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ 2 < p) ∧
      (n:ℚ)-1 < g U ∧ g U < n := by
  classical
  let N := Nat.find (o n)
  have hx : (n:ℚ)-1 < g (l N) := Nat.find_spec (o n)
  refine ⟨l N, fun _ h => (mem_filter.mp h).2, hx, ?_⟩
  cases hN : N with
  | zero =>
    simpa [l, g] using (show (0:ℚ)<n by exact_mod_cast hn)
  | succ k =>
    have hk : ¬ (n:ℚ)-1 < g (l k) :=
      Nat.find_min (o n) (show k < N by omega)
    rw [B]
    split_ifs with hp
    · have : (1:ℚ)/(k:ℚ) < 1 := (div_lt_one (by exact_mod_cast hp.1.pos)).mpr (by exact_mod_cast hp.1.one_lt)
      linarith
    · linarith

def s (M n : ℕ) : Finset ℕ :=
  n.bitIndices.toFinset.image (fun i => M / 2^i)

lemma P {n i : ℕ} (hi : i ∈ n.bitIndices.toFinset) : 2^i ≤ n := by
  simpa using (Finset.single_le_sum (fun j (_ : j ∈ n.bitIndices.toFinset) =>
    Nat.zero_le (2^j)) hi)

lemma t (M n : ℕ) (hM : 0 < M)
    (hd : ∀ i ∈ n.bitIndices.toFinset, 2^i ∣ M) :
    g (s M n) = n / (M:ℚ) ∧
      ∀ k ∈ s M n, 0 < k ∧ k ∣ M ∧ k ≤ M ∧ M ≤ k*n := by
  have he i hi := Nat.div_mul_cancel (hd i hi)
  constructor
  · unfold g s
    rw [sum_image]
    · calc
        _ = ∑ i ∈ n.bitIndices.toFinset, (2^i : ℚ) / M := by
          apply sum_congr rfl
          intro i hi
          rw [Rat.natCast_div _ _ (hd i hi)]
          push_cast
          field_simp
        _ = _ := by rw [← Finset.sum_div]; norm_cast; simp
    · intro i hi j hj hij
      have y : 0 < M / 2^i := Nat.div_pos (Nat.le_of_dvd hM (hd i hi)) (by positivity)
      have hx := he j hj
      change M / 2^i = M / 2^j at hij
      rw [← hij] at hx
      have q7 := Nat.eq_of_mul_eq_mul_left y ((he i hi).trans hx.symm)
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) q7
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have y := Nat.div_pos (Nat.le_of_dvd hM (hd i hi)) (show 0 < 2^i by positivity)
    exact ⟨y, ⟨2^i, (he i hi).symm⟩, Nat.div_le_self ..,
      (he i hi).symm.le.trans (Nat.mul_le_mul_left _ (P hi))⟩

lemma q9 (q b : ℕ) (hb : b < q) :
    ∃ F : Finset ℕ, g F = b/(q:ℚ) ∧
      ∀ k ∈ F, 0 < k ∧ k ∣ q * 2^q := by
  let D := 2^q
  have hD : q < D := Nat.lt_two_pow_self
  have hq : 0 < q := by omega
  have q8 : 0 < D := by omega
  let u := b*D/q
  let v := b*D%q
  have hu : u < D := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
  have hv : v < q := Nat.mod_lt _ hq
  have q7 : v+q*u=b*D := Nat.mod_add_div .. 
  have hd {j i : ℕ} (hj : j < D) (hi : i ∈ j.bitIndices.toFinset) : 2^i ∣ D := by
    have hh := (P hi).trans hj.le
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh)
  obtain ⟨hs, hs'⟩ := t D u q8 (fun _ hi => hd hu hi)
  obtain ⟨ht, ht'⟩ := t (q*D) v (Nat.mul_pos hq q8)
    (fun _ hi => (hd (hv.trans hD) hi).trans (dvd_mul_left D q))
  have V : Disjoint (s D u) (s (q*D) v) := by
    apply Finset.disjoint_left.mpr
    intro k h₁ h₂
    obtain ⟨hk, _, _, hx⟩ := ht' k h₂
    have hy := (hs' k h₁).2.2.1
    nlinarith [Nat.mul_le_mul_left v hy, Nat.mul_lt_mul_of_pos_right hv q8]
  refine ⟨s D u ∪ s (q*D) v, ?_, ?_⟩
  · rw [g, sum_union V]
    change g (s D u) + g (s (q*D) v) = _
    rw [hs, ht]
    push_cast
    have hrat : (v:ℚ)+q*u=b*D := by exact_mod_cast q7
    field_simp
    linarith
  · intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact ⟨(hs' k h).1, (hs' k h).2.1.trans (dvd_mul_left D q)⟩
    · exact ⟨(ht' k h).1, (ht' k h).2.1⟩

lemma G (r : ℚ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (z : ℕ) (F : Finset ℕ), r.den < z ∧ r.den ∣ z ∧
      1/(z:ℚ) + g F = r ∧
      ∀ k ∈ F, 0 < k ∧ ∀ p : ℕ, p.Prime → 2 < p → p ∣ r.den → ¬p ∣ k := by
  let d := r.den
  let a := r.num.natAbs
  have hd : 0 < d := r.den_pos
  have ha : (a:ℚ) = r.num := by
    have q5 : 0 ≤ r.num := Rat.num_nonneg.mpr hr.le
    have e : (a:ℤ) = r.num := Int.natAbs_of_nonneg q5
    exact_mod_cast e
  have L : (a:ℚ) / d = r := by rw [ha]; exact Rat.num_div_den r
  have hdQ : 0 < (d:ℚ) := by exact_mod_cast hd
  have hlt : a < d := by
    exact_mod_cast (div_lt_one hdQ).mp (L.trans_lt hr')
  have ha0 : 0 < a := by
    by_contra! hz
    have h0 : a=0 := by omega
    simp [h0] at L
    linarith
  obtain ⟨j, _, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime r.reduced (show 1 < d by omega)
  let q := j + 2*d
  have hq : 1 < q := by dsimp [q]; omega
  have q17 : a*q%d=1 := by
    change a*j%d=1 at hj
    simpa [q, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_mod_self_left] using hj
  let b := a*q/d
  have W : 1+d*b=a*q := by
    have e := Nat.mod_add_div (a*q) d
    rwa [q17] at e
  have hb : b<q := (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
  obtain ⟨F, hF, hF'⟩ := q9 q b hb
  refine ⟨d*q, F, ?_, dvd_mul_right .., ?_, ?_⟩
  · change d < d*q
    nlinarith
  · rw [hF, ← L]
    push_cast
    have he : (1:ℚ)+d*b=a*q := by exact_mod_cast W
    have hqQ : (q:ℚ) ≠ 0 := by positivity
    field_simp
    linarith
  · intro k h
    refine ⟨(hF' k h).1, ?_⟩
    intro p hp hp2 hpd hpk
    rcases hp.dvd_mul.mp (hpk.trans (hF' k h).2) with hpq | hp2'
    · have he : p ∣ 1+d*b := W ▸ dvd_mul_of_dvd_right hpq a
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpd b)).mpr he)
    · have := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow hp2')
      omega

lemma Z (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset ℕ, (∀ k ∈ S, 0 < k) ∧ g S = n ∧
      ∀ T ⊂ S, ∀ m : ℕ, 0 < m → g T ≠ m := by
  classical
  obtain ⟨U, hU, Y, q1⟩ := E n hn
  let r := (n:ℚ) - g U
  have hr : 0 < r := sub_pos.mpr q1
  have hr' : r < 1 := by dsimp [r]; linarith
  have J : ∀ p ∈ U, p ∣ r.den := by
    intro p hp
    have hd := O (hU p hp).1 hp (fun k hk q4 =>
      ⟨(hU k hk).1.pos, fun h => q4 ((Nat.prime_dvd_prime_iff_eq (hU p hp).1 (hU k hk).1).mp h).symm⟩)
    have e : g U = n-r := by dsimp [r]; ring
    rw [e] at hd
    simpa using hd.trans (Rat.sub_den_dvd (n:ℚ) r)
  obtain ⟨z, F, hz, hdz, q18, hF⟩ := G r hr hr'
  have hz0 : 0 < z := lt_trans r.den_pos hz
  have w {p k} (hp : p ∈ U) (hk : k ∈ F) : ¬p ∣ k :=
    (hF k hk).2 p (hU p hp).1 (hU p hp).2 (J p hp)
  have V : Disjoint U F :=
    by
    apply Finset.disjoint_left.mpr
    intro k hp hk
    exact w hp hk (dvd_refl _)
  have y : ∀ k ∈ U ∪ F, 0 < k := by
    intro k hk
    rcases mem_union.mp hk with h | h
    · exact (hU k h).1.pos
    · exact (hF k h).1
  have hUn : U.Nonempty := by
    by_contra! h
    rw [h] at Y
    simp [g] at Y
    have h1 : (1:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨p₀, hp₀⟩ := hUn
  have q6 : z ∉ U ∪ F := by
    intro h
    rcases mem_union.mp h with hu | hf
    · exact (not_le.mpr hz) (Nat.le_of_dvd r.den_pos (J z hu))
    · exact w hp₀ hf ((J p₀ hp₀).trans hdz)
  let S := insert z (U ∪ F)
  have q0 : ∀ k ∈ S, 0 < k := by
    intro k hk
    rcases mem_insert.mp hk with rfl | h
    · exact hz0
    · exact y k h
  have hS : g S = n := by
    change g (insert z (U ∪ F)) = _
    rw [g, sum_insert q6, sum_union V]
    change 1/(z:ℚ) + (g U + g F) = n
    dsimp [r] at q18
    linarith
  have Q : g F < 1 := by
    have : (0:ℚ) < 1 / z := by positivity
    linarith
  have H (T : Finset ℕ) (ht : T ⊆ U ∪ F) (hT : T.Nonempty)
      (j : ℤ) (he : g T = j) : False := by
    have q13 : T ⊆ F := by
      intro p hpt
      rcases mem_union.mp (ht hpt) with hp | hf
      · exfalso
        have hd := O (hU p hp).1 hpt (fun k hk q4 => by
          refine ⟨y k (ht hk), ?_⟩
          rcases mem_union.mp (ht hk) with h | h
          · exact fun h' => q4 ((Nat.prime_dvd_prime_iff_eq (hU p hp).1 (hU k h).1).mp h').symm
          · exact w hp h)
        rw [he, Rat.den_intCast] at hd
        exact (hU p hp).1.not_dvd_one hd
      · exact hf
    have hle : g T ≤ g F :=
      sum_le_sum_of_subset_of_nonneg q13 (fun i _ _ => by positivity)
    have q10 : 0 < g T :=
      Finset.sum_pos (fun i hi => by exact one_div_pos.mpr (by exact_mod_cast y i (ht hi))) hT
    have h1 : (j:ℚ) < 1 := he ▸ hle.trans_lt Q
    have h2 : 0 < (j:ℚ) := he ▸ q10
    have : j < 1 := by exact_mod_cast h1
    have : 0 < j := by exact_mod_cast h2
    omega
  refine ⟨S,q0,hS,?_⟩
  intro T hT m hm he
  by_cases hzt : z ∈ T
  · let C := S \ T
    have hc : C.Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hT)
    have q2 : C ⊆ U ∪ F := by
      intro k hk
      rcases mem_sdiff.mp hk with ⟨hkS,hkT⟩
      rcases mem_insert.mp hkS with rfl | h
      · exact (hkT hzt).elim
      · exact h
    apply H C q2 hc ((n:ℤ)-m)
    have X := Finset.sum_sdiff hT.subset (f := fun k : ℕ => 1 / (k:ℚ))
    change g C + g T = g S at X
    push_cast
    linarith
  · have hts : T ⊆ U ∪ F := by
      intro k hk
      rcases mem_insert.mp (hT.subset hk) with rfl | h
      · exact (hzt hk).elim
      · exact h
    have q16 : T.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h0
      have he0 : (0:ℚ) = m := by simpa [h0, g] using he
      exact (Nat.cast_pos.mpr hm : (0:ℚ) < m).ne he0
    exact H T hts q16 m (by exact_mod_cast he)

end R

theorem OMA.solution : type_of% @OMA.S_mo_215301.main := R.Z
