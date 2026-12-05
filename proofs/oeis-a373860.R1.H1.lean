import OMAReductions.R_oeis_a373860_R1

namespace OMA.Permutation373860

open OMA.S_oeis_a373860

def recent (l : List ℕ) (r : ℕ) : ℕ :=
  (l.find? fun x => x % 2 == r).getD 0

lemma terms_succ (n : ℕ) : terms (n + 1) = next (terms n) :: terms n := rfl

lemma recent_cons (x : ℕ) (l : List ℕ) (r : ℕ) :
    recent (x :: l) r = if x % 2 = r then x else recent l r := by
  by_cases h : x % 2 = r <;> simp [recent, h]

lemma partner_succ (n : ℕ) :
    partner (terms (n + 1)) = recent (terms n) (next (terms n) % 2) := rfl

lemma next_spec {l : List ℕ} (h : 1 < partner l) :
    1 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (partner l) := by
  let s : Set ℕ := {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)}
  have hlarge : l.sum < (l.sum + 1) * partner l :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
  have hne : s.Nonempty := by
    refine ⟨(l.sum + 1) * partner l, by omega, ?_, ?_⟩
    · exact fun hm => (Nat.not_le_of_lt hlarge) (List.le_sum_of_mem hm)
    · simpa using h
  have hs : next l ∈ s := Nat.sInf_mem hne
  obtain ⟨hpos, hnew, hg⟩ := hs
  exact ⟨lt_of_lt_of_le hg (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)), hnew, hg⟩

lemma history (n : ℕ) :
    (1 < partner (terms n) ∧ partner (terms n) ∈ terms n) ∧
    ∀ r < 2, 1 < recent (terms n) r ∧ recent (terms n) r ∈ terms n := by
  induction n with
  | zero =>
    constructor
    · decide
    · intro r hr
      interval_cases r <;> decide
  | succ n ih =>
    constructor
    · obtain ⟨h, hm⟩ := ih.2 (next (terms n) % 2) (Nat.mod_lt _ (by decide))
      rw [partner_succ, terms_succ]
      exact ⟨h, List.mem_cons_of_mem _ hm⟩
    · intro r hr
      rw [terms_succ, recent_cons]
      split
      · exact ⟨(next_spec ih.1.1).1, List.mem_cons_self⟩
      · exact ⟨(ih.2 r hr).1, List.mem_cons_of_mem _ (ih.2 r hr).2⟩

lemma step_spec (n : ℕ) :
    1 < next (terms n) ∧ next (terms n) ∉ terms n ∧ 1 < Nat.gcd (next (terms n)) (partner (terms n)) :=
  next_spec (history n).1.1

lemma min_bound {m d : ℕ} (n : ℕ) (hm : 0 < m) (hun : m ∉ terms n)
    (hd : 1 < d) (hdm : d ∣ m) (hdp : d ∣ partner (terms n)) : next (terms n) ≤ m := by
  apply Nat.sInf_le (s := {x | 0 < x ∧ x ∉ terms n ∧ 1 < Nat.gcd x (partner (terms n))})
  exact ⟨hm, hun, hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
    (Nat.dvd_gcd hdm hdp))⟩

lemma hist_mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j hj ih => exact List.mem_cons_of_mem _ ih

lemma step_mem_after {i j : ℕ} (h : i < j) : next (terms i) ∈ terms j :=
  hist_mono (i := i + 1) h (by rw [terms_succ]; exact List.mem_cons_self)

lemma steps_injective : Function.Injective (fun n => next (terms n)) := by
  intro i j hij
  change next (terms i) = next (terms j) at hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((step_spec j).2.1 (hij ▸ step_mem_after h))
  · exact h
  · exact False.elim ((step_spec i).2.1 (hij ▸ step_mem_after h))

lemma eventually_above (C : ℕ) : ∃ N, ∀ n ≥ N, C < next (terms n) := by
  induction C with
  | zero => exact ⟨0, fun n _ => lt_trans Nat.zero_lt_one (step_spec n).1⟩
  | succ C ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ i, next (terms i) = C + 1
    · obtain ⟨i, hi⟩ := h
      refine ⟨max N (i + 1), fun n hn => ?_⟩
      have hlt := hN n (le_trans (le_max_left _ _) hn)
      have hni : next (terms n) ≠ C + 1 := fun he => (by omega : n ≠ i) (steps_injective (he.trans hi.symm))
      omega
    · exact ⟨N, fun n hn => by
        have := hN n hn
        have : next (terms n) ≠ C + 1 := fun he => h ⟨n, he⟩
        omega⟩

def Used (x : ℕ) : Prop := ∃ n, x ∈ terms n

lemma past_or_later (N : ℕ) {x : ℕ} (hu : Used x) :
    x ∈ terms N ∨ ∃ i ≥ N, next (terms i) = x := by
  obtain ⟨n, hn⟩ := hu
  induction n with
  | zero => exact Or.inl (hist_mono (Nat.zero_le _) hn)
  | succ n ih =>
    rw [terms_succ, List.mem_cons] at hn
    rcases hn with h | h
    · subst x
      by_cases hi : N ≤ n
      · exact Or.inr ⟨n, hi, rfl⟩
      · exact Or.inl (step_mem_after (by omega))
    · exact ih h

lemma common_prime_bound {C : ℕ} (hC : 0 < C) (hu : ∀ p > 1, ¬Used (C * p)) (n : ℕ) :
    ∃ p, Nat.Prime p ∧ p ∣ partner (terms n) ∧ p ∣ next (terms n) ∧ next (terms n) ≤ C * p := by
  have hg := (step_spec n).2.2
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (next (terms n)) (partner (terms n)) ≠ 1)
  obtain ⟨hb, hm⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨p, hp, hm, hb, min_bound n (Nat.mul_pos hC hp.pos)
    (fun h => hu p hp.one_lt ⟨n, h⟩) hp.one_lt (dvd_mul_left _ _) hm⟩

-- Each new term is a shared prime times a cofactor of size at most C.
lemma bounded_factors {C : ℕ} (hC : 4 ≤ C) (hu : ∀ p > 1, ¬Used (C * p)) (n : ℕ) :
    ∀ x ∈ terms n, ∀ q : ℕ, Nat.Prime q → q ∣ x → q ≤ C := by
  induction n with
  | zero =>
    intro x hx q _ hq
    simp [terms] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact (Nat.le_of_dvd (by decide) hq).trans (by omega)
  | succ n ih =>
    intro x hx q hq hqx
    rw [terms_succ, List.mem_cons] at hx
    rcases hx with rfl | hx
    · obtain ⟨p, hp, hm, hb, hle⟩ := common_prime_bound (by omega) hu n
      have hpC := ih _ (history n).1.2 p hp hm
      obtain ⟨k, hk⟩ := hb
      rw [hk, Nat.mul_comm C p] at hle
      rw [hk] at hqx
      rcases hq.dvd_mul.mp hqx with hd | hd
      · exact (Nat.le_of_dvd hp.pos hd).trans hpC
      · have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (Nat.zero_lt_one.trans (step_spec n).1))
        exact (Nat.le_of_dvd hkpos hd).trans ((Nat.mul_le_mul_left_iff hp.pos).mp hle)
    · exact ih x hx q hq hqx

-- A last even term would leave every multiple of a sufficiently large even C unused.
lemma evens_often (N : ℕ) : ∃ i ≥ N, next (terms i) % 2 = 0 := by
  by_contra! hnone
  let C := 2 * ((terms N).sum + 5)
  have hC : 4 ≤ C := by dsimp [C]; omega
  have hu : ∀ p > 1, ¬Used (C * p) := by
    intro p hp hused
    rcases past_or_later N hused with hm | ⟨i, hi, he⟩
    · have hle := List.le_sum_of_mem hm
      have hlo := Nat.le_mul_of_pos_right C (by omega : 0 < p)
      dsimp [C] at hlo hle
      omega
    · apply hnone i hi
      simp [he, C, Nat.mul_assoc]
  obtain ⟨k, hk⟩ := eventually_above (C * C)
  obtain ⟨p, hp, hm, _, hle⟩ := common_prime_bound (by omega) hu k
  have hpC := bounded_factors hC hu k _ (history k).1.2 p hp hm
  exact (Nat.not_le_of_lt (hk k le_rfl)) (hle.trans (Nat.mul_le_mul_left C hpC))

-- The first subsequent even term selects the given even term as its partner.
lemma even_becomes_partner {i : ℕ} (hi : next (terms i) % 2 = 0) :
    ∃ k ≥ i, partner (terms k) = next (terms i) := by
  classical
  let j := Nat.find (evens_often (i + 1))
  have hj : i + 1 ≤ j ∧ next (terms j) % 2 = 0 := Nat.find_spec (evens_often (i + 1))
  have hrec (t : ℕ) (ht : i + 1 ≤ t) : t ≤ j → recent (terms t) 0 = next (terms i) := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [terms_succ, recent_cons, if_pos hi]
    | succ t ht ih =>
      intro hs
      have hodd : next (terms t) % 2 ≠ 0 := fun he =>
        Nat.find_min (evens_often (i + 1)) (by omega : t < j) ⟨ht, he⟩
      rw [terms_succ, recent_cons, if_neg hodd]
      exact ih (by omega)
  refine ⟨j + 1, by omega, ?_⟩
  rw [partner_succ, hj.2]
  exact hrec j hj.1 le_rfl

-- An unused multiple would bound the greedy choice at every such partner.
lemma used_from_partners {d m : ℕ} (hd : 1 < d) (hm : 0 < m) (hdm : d ∣ m)
    (h : ∀ N, ∃ k ≥ N, d ∣ partner (terms k)) : Used m := by
  by_contra hu
  obtain ⟨N, hN⟩ := eventually_above m
  obtain ⟨k, hk, hdk⟩ := h N
  exact (Nat.not_le_of_lt (hN k hk)) (min_bound k hm (fun hx => hu ⟨k, hx⟩) hd hdm hdk)

lemma even_used {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) : Used m := by
  apply used_from_partners (by decide : 1 < 2) hm he
  intro N
  obtain ⟨i, hi, heven⟩ := evens_often N
  obtain ⟨k, hk, hmate⟩ := even_becomes_partner heven
  exact ⟨k, hi.trans hk, hmate ▸ Nat.dvd_of_mod_eq_zero heven⟩

lemma all_used (m : ℕ) (hm : 0 < m) : Used m := by
  by_cases hm1 : m = 1
  · subst m
    exact ⟨0, by decide⟩
  apply used_from_partners (by omega : 1 < m) hm (dvd_refl m)
  intro N
  -- This even multiple must occur beyond the given history.
  let v := (2 * ((terms N).sum + 1)) * m
  have hv : 0 < v := by dsimp [v]; positivity
  have he : 2 ∣ v := by simp [v, Nat.mul_assoc]
  obtain hmem | ⟨i, hi, heq⟩ := past_or_later N (even_used hv he)
  · have hle := List.le_sum_of_mem hmem
    have hlo := Nat.le_mul_of_pos_right (2 * ((terms N).sum + 1)) hm
    dsimp [v] at hle
    omega
  · have hpar : next (terms i) % 2 = 0 := heq ▸ Nat.mod_eq_zero_of_dvd he
    obtain ⟨k, hk, hkval⟩ := even_becomes_partner hpar
    exact ⟨k, hi.trans hk, hkval ▸ heq ▸ dvd_mul_left m _⟩

lemma used_pos {x : ℕ} (h : Used x) : 0 < x := by
  rcases past_or_later 0 h with hx | ⟨i, _, rfl⟩
  · simp [terms] at hx
    omega
  · exact Nat.zero_lt_one.trans (step_spec i).1

lemma hist_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms_succ, ih, Nat.add_right_comm]

lemma hist_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih => exact List.nodup_cons.mpr ⟨(step_spec n).2.1, ih⟩

lemma read_stable {i n k : ℕ} (hn : n ≤ k) (hi : i < n + 4) :
    (terms k).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  induction k, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · rw [List.length_reverse, hist_length]
      omega

lemma read_at (i n : ℕ) (hi : i - 1 < n + 4) : a i = (terms n).reverse.getD (i - 1) 0 := by
  unfold a
  rcases le_total i n with h | h
  · exact (read_stable h (by omega)).symm
  · exact read_stable h hi

lemma permutes : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    change 1 ≤ a i
    apply used_pos
    refine ⟨i, List.mem_reverse.mp ?_⟩
    have hlen : i - 1 < (terms i).reverse.length := by rw [List.length_reverse, hist_length]; omega
    rw [a, List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem ..
  · intro i hi j hj heq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    let n := i + j
    have hi' : i - 1 < n + 4 := by dsimp [n]; omega
    have hj' : j - 1 < n + 4 := by dsimp [n]; omega
    rw [read_at i n hi', read_at j n hj'] at heq
    have hinj := (List.getD_inj (by simpa [hist_length] using hi')
      (by simpa [hist_length] using hj') (List.nodup_reverse.mpr (hist_nodup n))).mp heq
    omega
  · intro m hm
    obtain ⟨n, hn⟩ := all_used m hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr hn)
    refine ⟨i + 1, Nat.le_add_left 1 i, ?_⟩
    have hi' : i < n + 4 := by simpa [hist_length] using hi
    rw [read_at (i + 1) n (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
    exact he

end OMA.Permutation373860

theorem OMA.solution : OMA.R_oeis_a373860_R1.H1 := by
  exact OMA.Permutation373860.permutes
