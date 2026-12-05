import OMAStatements.S_oeis_a332009
open Finset Nat List

/-!
Derangements of `{1, ..., n}` with exactly one descent are the words `sort A ++ sort B` where
`A ∋ n`, `1 ∉ A` and `B` is the complement of `A`. Summing their first letters `min A` gives
`3 * 2^(n-2) - 1` over `2^(n-2)` words, and the numerator is coprime to the denominator.
-/

namespace A332009Proof

open OMA.S_oeis_a332009

private theorem descents_zero_of_pairwise :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → descents l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    have hab : a ≤ b := rel_of_pairwise_cons h (by simp)
    have ih := descents_zero_of_pairwise (b :: t) h.of_cons
    have hn : ¬ b < a := by omega
    simp only [descents, ih, hn, if_false]

private theorem pairwise_of_descents_zero :
    ∀ l : List ℕ, descents l = 0 → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [descents] at h
    split_ifs at h with hb
    · omega
    · have ih := pairwise_of_descents_zero (b :: t) (by omega)
      refine List.Pairwise.cons ?_ ih
      intro x hx
      rcases mem_cons.1 hx with rfl | hx
      · omega
      · exact le_trans (by omega) (rel_of_pairwise_cons ih hx)

private theorem desc_one : ∀ l : List ℕ, descents l = 1 →
    ∃ u v : List ℕ, l = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧ u.Pairwise (· ≤ ·) ∧ v.Pairwise (· ≤ ·)
  | [], h => by simp [descents] at h
  | [_], h => by simp [descents] at h
  | a :: b :: t, h => by
    simp only [descents] at h
    split_ifs at h with hb
    · exact ⟨[a], b :: t, rfl, by simp, by simp, pairwise_singleton _ _,
        pairwise_of_descents_zero _ (by omega)⟩
    · obtain ⟨u, v, huv, hu, hv, pu, pv⟩ := desc_one (b :: t) (by omega)
      obtain ⟨c, u', rfl⟩ := exists_cons_of_ne_nil hu
      have hc : c = b := by
        simp only [cons_append, cons.injEq] at huv
        exact huv.1.symm
      subst hc
      refine ⟨a :: c :: u', v, by rw [huv]; rfl, by simp, hv, ?_, pv⟩
      refine List.Pairwise.cons ?_ pu
      intro x hx
      rcases mem_cons.1 hx with rfl | hx
      · omega
      · exact le_trans (by omega) (rel_of_pairwise_cons pu hx)

private theorem descents_append_aux : ∀ (u : List ℕ) (b : ℕ) (v : List ℕ),
    u.Pairwise (· ≤ ·) → (b :: v).Pairwise (· ≤ ·) → (∃ x ∈ u, b < x) →
    descents (u ++ b :: v) = 1
  | [], _, _, _, _, h => by simp at h
  | [a], b, v, _, hv, h => by
    obtain ⟨x, hx, hbx⟩ := h
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [singleton_append, descents, descents_zero_of_pairwise _ hv, hbx, if_true]
  | a :: a' :: u, b, v, hu, hv, h => by
    have haa : a ≤ a' := rel_of_pairwise_cons hu (by simp)
    have h' : ∃ x ∈ a' :: u, b < x := by
      obtain ⟨x, hx, hbx⟩ := h
      rcases mem_cons.1 hx with rfl | hx
      · exact ⟨a', by simp, by omega⟩
      · exact ⟨x, hx, hbx⟩
    have ih := descents_append_aux (a' :: u) b v hu.of_cons hv h'
    have hn : ¬ a' < a := by omega
    simp only [cons_append] at ih ⊢
    simp only [descents, ih, hn, if_false]

private theorem descents_append_one (u v : List ℕ) (hu : u.Pairwise (· ≤ ·))
    (hv : v.Pairwise (· ≤ ·)) (h : ∃ x ∈ u, ∃ y ∈ v, y < x) : descents (u ++ v) = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rcases v with _ | ⟨b, v⟩
  · simp at hy
  · have hb : b ≤ y := by
      rcases mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · exact rel_of_pairwise_cons hv hy
    exact descents_append_aux u b v hu hv ⟨x, hx, by omega⟩

private theorem lowbound : ∀ (l : List ℕ) (c : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, c ≤ x) →
    ∀ i (h : i < l.length), c + i ≤ l[i]
  | [], _, _, _, i, h => by simp at h
  | a :: t, c, hp, hc, i, h => by
    rcases i with _ | j
    · simpa using hc a (by simp)
    · have := lowbound t (c + 1) hp.of_cons (fun x hx => by
        have h1 := hc a (by simp)
        have h2 := rel_of_pairwise_cons hp hx
        omega) j (by simpa using h)
      simp only [getElem_cons_succ]
      omega

private theorem upbound : ∀ (l : List ℕ) (M : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x ≤ M) →
    ∀ i (h : i < l.length), l[i] + l.length ≤ M + 1 + i
  | [], _, _, _, i, h => by simp at h
  | a :: t, M, hp, hM, i, h => by
    have ih := upbound t M hp.of_cons (fun x hx => hM x (by simp [hx]))
    rcases i with _ | j
    · rcases t with _ | ⟨b, t'⟩
      · have := hM a (by simp)
        simp
        omega
      · have h1 := ih 0 (by simp)
        have h2 : a < b := rel_of_pairwise_cons hp (by simp)
        simp only [getElem_cons_zero, length_cons] at h1 ⊢
        omega
    · have := ih j (by simpa using h)
      simp only [getElem_cons_succ, length_cons]
      omega

/-- The derangement with one descent attached to `s ⊆ {2, ..., n-1}`. -/
private def g (n : ℕ) (s : Finset ℕ) : List ℕ :=
  (insert n s).sort ++ (Finset.Icc 1 n \ insert n s).sort

private theorem pairwise_lt_sort (s : Finset ℕ) : (s.sort).Pairwise (· < ·) :=
  sortedLT_iff_pairwise.1 (sortedLT_sort s)

private theorem mem_D (n k : ℕ) (w : List ℕ) :
    w ∈ derangementsWithDescents n k ↔
      w.Perm (range' 1 n) ∧ IsDerangement w ∧ descents w = k := by
  unfold derangementsWithDescents perms
  simp [mem_filter, mem_permutations]

private theorem g_mem (n : ℕ) (hn : 2 ≤ n) (s : Finset ℕ) (hs : s ⊆ Finset.Ico 2 n) :
    (g n s).Perm (range' 1 n) ∧ IsDerangement (g n s) ∧ descents (g n s) = 1 := by
  set A := insert n s with hAdef
  set B := Finset.Icc 1 n \ A with hBdef
  have hA : ∀ x ∈ A, 2 ≤ x ∧ x ≤ n := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hn, le_rfl⟩
    · have := mem_Ico.1 (hs hx)
      omega
  have hnA : n ∈ A := mem_insert_self n s
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x < n := by
    intro x hx
    rw [hBdef, mem_sdiff, mem_Icc] at hx
    have : x ≠ n := fun h => hx.2 (h ▸ hnA)
    omega
  have h1B : 1 ∈ B := by
    rw [hBdef, mem_sdiff, mem_Icc]
    refine ⟨⟨le_rfl, by omega⟩, fun h => ?_⟩
    have := hA 1 h
    omega
  have hperm : (g n s).Perm (range' 1 n) := by
    rw [perm_ext_iff_of_nodup]
    · intro x
      simp only [g, ← hAdef, ← hBdef, mem_append, mem_sort, mem_range'_1]
      constructor
      · rintro (h | h)
        · have := hA x h
          omega
        · have := hB x h
          omega
      · intro h
        by_cases hx : x ∈ A
        · exact Or.inl hx
        · right
          rw [hBdef, mem_sdiff, mem_Icc]
          exact ⟨by omega, hx⟩
    · rw [g, nodup_append]
      refine ⟨sort_nodup _ _, sort_nodup _ _, ?_⟩
      intro a ha b hb hab
      rw [mem_sort] at ha hb
      rw [← hBdef, mem_sdiff] at hb
      exact hb.2 (hab ▸ ha)
    · exact nodup_range'
  refine ⟨hperm, ?_, ?_⟩
  · intro i hi
    have hlen := hperm.length_eq
    simp only [g, ← hAdef, ← hBdef, length_append, length_range'] at hlen
    by_cases hi' : i < A.sort.length
    · simp only [g, ← hAdef, ← hBdef]
      rw [getElem_append_left hi']
      have := lowbound A.sort 2 (pairwise_lt_sort A)
        (fun x hx => (hA x ((mem_sort _).1 hx)).1) i hi'
      omega
    · simp only [g, ← hAdef, ← hBdef]
      have hi2 : i < A.sort.length + B.sort.length := by
        simp only [g, ← hAdef, ← hBdef, length_append] at hi
        exact hi
      rw [getElem_append_right (by omega)]
      have := upbound B.sort (n - 1) (pairwise_lt_sort B)
        (fun x hx => by have := hB x ((mem_sort _).1 hx); omega) (i - A.sort.length)
        (by omega)
      omega
  · simp only [g, ← hAdef, ← hBdef]
    exact descents_append_one _ _ (pairwise_sort _ _) (pairwise_sort _ _)
      ⟨n, (mem_sort _).2 hnA, 1, (mem_sort _).2 h1B, by omega⟩

private theorem exists_g (n : ℕ) (hn : 2 ≤ n) (w : List ℕ) (hperm : w.Perm (range' 1 n))
    (hder : IsDerangement w) (hd : descents w = 1) :
    ∃ s, s ⊆ Finset.Ico 2 n ∧ g n s = w := by
  obtain ⟨u, v, rfl, hu, hv, pu, pv⟩ := desc_one w hd
  have hnd : (u ++ v).Nodup := hperm.nodup_iff.2 nodup_range'
  obtain ⟨ndu, ndv, disj⟩ := nodup_append.1 hnd
  have ndu' : u.Pairwise (· ≠ ·) := ndu
  have ndv' : v.Pairwise (· ≠ ·) := ndv
  have plu : u.Pairwise (· < ·) := (pu.and ndu').imp (fun h => lt_of_le_of_ne h.1 h.2)
  have plv : v.Pairwise (· < ·) := (pv.and ndv').imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ x, x ∈ u ++ v ↔ 1 ≤ x ∧ x < 1 + n := fun x => by
    rw [hperm.mem_iff, mem_range'_1]
  have hlen : u.length + v.length = n := by
    have := hperm.length_eq
    simpa using this
  have h1u : 1 ∉ u := by
    intro h1
    obtain ⟨j, hj, hj1⟩ := mem_iff_getElem.1 h1
    have := lowbound u 1 plu (fun x hx => ((hmem x).1 (mem_append_left _ hx)).1) j hj
    have hj0 : j = 0 := by omega
    subst hj0
    apply hder 0 (by simp only [length_append]; omega)
    rw [getElem_append_left hj]
    omega
  have hnv : n ∉ v := by
    intro hnv
    obtain ⟨j, hj, hjn⟩ := mem_iff_getElem.1 hnv
    have := upbound v n plv (fun x hx => by
      have := (hmem x).1 (mem_append_right _ hx)
      omega) j hj
    have hj' : j + 1 = v.length := by omega
    apply hder (u.length + j) (by simp only [length_append]; omega)
    rw [getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    omega
  have hnu : n ∈ u := by
    have := (hmem n).2 ⟨by omega, by omega⟩
    rcases mem_append.1 this with h | h
    · exact h
    · exact absurd h hnv
  refine ⟨u.toFinset.erase n, ?_, ?_⟩
  · intro x hx
    rw [mem_erase, mem_toFinset] at hx
    have := (hmem x).1 (mem_append_left _ hx.2)
    have hx1 : x ≠ 1 := fun h => h1u (h ▸ hx.2)
    rw [mem_Ico]
    omega
  · have hins : insert n (u.toFinset.erase n) = u.toFinset :=
      insert_erase (mem_toFinset.2 hnu)
    have hsu : u.toFinset.sort = u := (toFinset_sort (· ≤ ·) ndu).2 pu
    have hcomp : Finset.Icc 1 n \ u.toFinset = v.toFinset := by
      ext x
      rw [mem_sdiff, mem_Icc, mem_toFinset, mem_toFinset]
      constructor
      · rintro ⟨h1, h2⟩
        rcases mem_append.1 ((hmem x).2 ⟨h1.1, by omega⟩) with h | h
        · exact absurd h h2
        · exact h
      · intro h
        have := (hmem x).1 (mem_append_right _ h)
        exact ⟨⟨this.1, by omega⟩, fun h' => disj x h' x h rfl⟩
    have hsv : v.toFinset.sort = v := (toFinset_sort (· ≤ ·) ndv).2 pv
    rw [g, hins, hsu, hcomp, hsv]

private theorem prefix_nil (n : ℕ) (A C : Finset ℕ) (z : List ℕ) (hnA : n ∈ A)
    (hC : ∀ x ∈ C, x ≤ n) (h : C.sort = A.sort ++ z) : z = [] := by
  rcases z with _ | ⟨y, z⟩
  · rfl
  · exfalso
    have p := pairwise_lt_sort C
    rw [h] at p
    have hny : n < y := (pairwise_append.1 p).2.2 n ((mem_sort _).2 hnA) y (by simp)
    have hy : y ∈ C := by
      rw [← mem_sort (· ≤ ·), h]
      simp
    have := hC y hy
    omega

private theorem g_inj (n : ℕ) (s t : Finset ℕ) (hs : s ⊆ Finset.Ico 2 n)
    (ht : t ⊆ Finset.Ico 2 n) (h : g n s = g n t) : s = t := by
  have hle : ∀ (r : Finset ℕ), r ⊆ Finset.Ico 2 n → ∀ x ∈ insert n r, x ≤ n := by
    intro r hr x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · have := mem_Ico.1 (hr hx)
      omega
  have hnot : ∀ (r : Finset ℕ), r ⊆ Finset.Ico 2 n → n ∉ r := by
    intro r hr hn
    have := mem_Ico.1 (hr hn)
    omega
  have key : insert n s = insert n t := by
    unfold g at h
    rcases append_eq_append_iff.1 h with ⟨as, h1, _⟩ | ⟨bs, h1, _⟩
    · have := prefix_nil n _ _ as (mem_insert_self n s) (hle t ht) h1
      subst this
      rw [append_nil] at h1
      have := congrArg toFinset h1
      rw [sort_toFinset, sort_toFinset] at this
      exact this.symm
    · have := prefix_nil n _ _ bs (mem_insert_self n t) (hle s hs) h1
      subst this
      rw [append_nil] at h1
      have := congrArg toFinset h1
      rw [sort_toFinset, sort_toFinset] at this
      exact this
  rw [← erase_insert (hnot s hs), key, erase_insert (hnot t ht)]

private theorem sum_first (c : ℕ) : ∀ k a, a + k = c →
    (∑ t ∈ (Finset.Ico a c).powerset, firstLetter ((insert c t).sort)) + 1 = (a + 1) * 2 ^ k
  | 0, a, h => by
    subst h
    simp [firstLetter]
  | k + 1, a, h => by
    have hlt : a < c := by omega
    rw [← insert_Ico_add_one_left_eq_Ico hlt, sum_powerset_insert (by simp)]
    have ih := sum_first c k (a + 1) (by omega)
    have h2 : ∀ t ∈ (Finset.Ico (a + 1) c).powerset,
        firstLetter ((insert c (insert a t)).sort) = a := by
      intro t ht
      rw [mem_powerset] at ht
      rw [insert_comm, sort_insert (· ≤ ·)]
      · rfl
      · intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · omega
        · have := mem_Ico.1 (ht hb)
          omega
      · intro hb
        rcases mem_insert.1 hb with hb | hb
        · omega
        · have := mem_Ico.1 (ht hb)
          omega
    rw [sum_congr rfl h2, sum_const, card_powerset, card_Ico,
      smul_eq_mul]
    have hk : c - (a + 1) = k := by omega
    rw [hk, pow_succ]
    nlinarith [ih]

private theorem firstLetter_g (n : ℕ) (s : Finset ℕ) :
    firstLetter (g n s) = firstLetter ((insert n s).sort) := by
  have hne : (insert n s).sort ≠ [] :=
    ne_nil_of_mem ((mem_sort _).2 (mem_insert_self n s))
  obtain ⟨a, u, hu⟩ := exists_cons_of_ne_nil hne
  rw [g, hu]
  rfl

private theorem average_eq (n : ℕ) (hn : 2 ≤ n) :
    average n 1 =
      ((∑ t ∈ (Finset.Ico 2 n).powerset, firstLetter ((insert n t).sort) : ℕ) : ℚ) /
        ((2 ^ (n - 2) : ℕ) : ℚ) := by
  have hnd : (derangementsWithDescents n 1).Nodup :=
    (nodup_permutations _ nodup_range').filter _
  have hkey : (derangementsWithDescents n 1).toFinset = (Finset.Ico 2 n).powerset.image (g n) := by
    ext w
    simp only [mem_toFinset, mem_image, mem_powerset]
    rw [mem_D]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact exists_g n hn w h1 h2 h3
    · rintro ⟨s, hs, rfl⟩
      exact g_mem n hn s hs
  have hinj : Set.InjOn (g n) ((Finset.Ico 2 n).powerset : Set (Finset ℕ)) := by
    intro s hs t ht h
    exact g_inj n s t (mem_powerset.1 hs) (mem_powerset.1 ht) h
  unfold average
  rw [← sum_toFinset _ hnd, ← toFinset_card_of_nodup hnd, hkey,
    Finset.sum_image hinj, Finset.card_image_of_injOn hinj, Finset.card_powerset, Nat.card_Ico]
  simp only [firstLetter_g]

theorem num_den (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : ℕ, S + 1 = 3 * 2 ^ (n - 2) ∧ average n 1 = (S : ℚ) / ((2 ^ (n - 2) : ℕ) : ℚ) := by
  refine ⟨_, ?_, average_eq n hn⟩
  have := sum_first n (n - 2) 2 (by omega)
  simpa using this

theorem coprime_aux (S m : ℕ) (h : S + 1 = 3 * 2 ^ m) : Nat.Coprime S (2 ^ m) := by
  show Nat.gcd S (2 ^ m) = 1
  have h1 : Nat.gcd S (2 ^ m) ∣ S := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd S (2 ^ m) ∣ 3 * 2 ^ m := Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 3
  have h3 := dvd_sub h2 h1
  rw [show 3 * 2 ^ m - S = 1 by omega] at h3
  exact dvd_one.1 h3

end A332009Proof

open A332009Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a332009.main := by
  intro n hn
  obtain ⟨S, hS, hav⟩ := num_den n hn
  unfold OMA.S_oeis_a332009.T
  rw [hav]
  have hcop := coprime_aux S (n - 2) hS
  have := Rat.num_div_eq_of_coprime (a := (S : ℤ)) (b := ((2 ^ (n - 2) : ℕ) : ℤ))
    (by positivity) (by simpa using hcop)
  push_cast at this ⊢
  rw [this]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
    OMA.S_oeis_a332009.a083329, Int.natAbs_natCast] at hS ⊢
  omega
