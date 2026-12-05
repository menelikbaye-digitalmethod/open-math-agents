import OMAStatements.S_oeis_a360633

/-!
Reduction oeis-a360633.R1 of OEIS A360633.
Following the multiplicative decomposition invariant and two-step least-missing
observation noted by @diptobiswas, we split the conjecture into two hypotheses:
- H1: every greedy prefix extends to a complete unique multiplicative factorization
  U * V = N_{>0} whenever all prior greedy choices satisfy the factor-2 overshoot bound
  a(s + 1) < 2 * mex s.
- H2: given extendability at step t >= 2, the next greedy choice satisfies a(t + 1) < 2 * mex t.
Inside this file we prove well-definedness of the greedy sequence, positivity,
the base case at t = 2, and the two-step least-missing theorem showing H1 -> H2 -> main.
-/

-- Credit: @pankovpv

namespace OMA.R_oeis_a360633_R1

open OMA.S_oeis_a360633

/-- `m` appears as a product `l[i] * l[j]` with `i` even and `j` odd in `prefixList t`. -/
private def InProd (t m : ℕ) : Prop :=
  ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
    (prefixList t).getD i 0 * (prefixList t).getD j 0 = m

/-- The least positive integer missing from the product table of `prefixList t`. -/
private noncomputable def mex (t : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ InProd t m}

/-- `prefixList t` extends to a complete unique multiplicative decomposition of the positive integers. -/
private def Extendable (t : ℕ) : Prop :=
  ∃ U V : Set ℕ,
    (∀ u ∈ U, 0 < u) ∧
    (∀ v ∈ V, 0 < v) ∧
    (∀ i : ℕ, i < t → i % 2 = 0 → (prefixList t).getD i 0 ∈ U) ∧
    (∀ j : ℕ, j < t → j % 2 = 1 → (prefixList t).getD j 0 ∈ V) ∧
    (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m)

/-- Under the factor-2 overshoot bound on all prior steps, `prefixList t` extends to a
complete unique multiplicative decomposition of the positive integers. -/
def H1 : Prop :=
  let inProd (t m : ℕ) : Prop :=
    ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
      (prefixList t).getD i 0 * (prefixList t).getD j 0 = m
  let mexOf (t : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ¬ inProd t m}
  let ext (t : ℕ) : Prop :=
    ∃ U V : Set ℕ,
      (∀ u ∈ U, 0 < u) ∧
      (∀ v ∈ V, 0 < v) ∧
      (∀ i : ℕ, i < t → i % 2 = 0 → (prefixList t).getD i 0 ∈ U) ∧
      (∀ j : ℕ, j < t → j % 2 = 1 → (prefixList t).getD j 0 ∈ V) ∧
      (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m)
  ∀ t : ℕ, 2 ≤ t →
    (∀ s : ℕ, 2 ≤ s → s < t → a360613 (s + 1) < 2 * mexOf s) →
    ext t

/-- Given a complete unique multiplicative extension at step `t`, the next greedy term
stays strictly below `2 * mex t`. -/
def H2 : Prop :=
  let inProd (t m : ℕ) : Prop :=
    ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
      (prefixList t).getD i 0 * (prefixList t).getD j 0 = m
  let mexOf (t : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ¬ inProd t m}
  let ext (t : ℕ) : Prop :=
    ∃ U V : Set ℕ,
      (∀ u ∈ U, 0 < u) ∧
      (∀ v ∈ V, 0 < v) ∧
      (∀ i : ℕ, i < t → i % 2 = 0 → (prefixList t).getD i 0 ∈ U) ∧
      (∀ j : ℕ, j < t → j % 2 = 1 → (prefixList t).getD j 0 ∈ V) ∧
      (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m)
  ∀ t : ℕ, 2 ≤ t → ext t → a360613 (t + 1) < 2 * mexOf t

lemma prefixList_length (n : ℕ) : (prefixList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

lemma getD_append_left (l : List ℕ) (x i : ℕ) (hi : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_last (l : List ℕ) (x : ℕ) :
    (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_prefixList_append_last (t x : ℕ) :
    (prefixList t ++ [x]).getD t 0 = x := by
  have h := getD_append_last (prefixList t) x
  rwa [prefixList_length] at h

lemma getD_prefixList_append_left (t x i : ℕ) (hi : i < t) :
    (prefixList t ++ [x]).getD i 0 = (prefixList t).getD i 0 :=
  getD_append_left (prefixList t) x i (by rw [prefixList_length]; exact hi)

lemma prefixList_getD_succ (n i : ℕ) (hi : i < n) :
    (prefixList (n + 1)).getD i 0 = (prefixList n).getD i 0 := by
  change (prefixList n ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}]).getD i 0 =
    (prefixList n).getD i 0
  exact getD_prefixList_append_left n _ i hi

lemma prefixList_getD_mono {n m i : ℕ} (hi : i < n) (hnm : n ≤ m) :
    (prefixList m).getD i 0 = (prefixList n).getD i 0 := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    rw [prefixList_getD_succ k i (lt_of_lt_of_le hi hnk), ih]

lemma a360613_succ_eq (t : ℕ) :
    a360613 (t + 1) = sInf {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])} := by
  change (prefixList t ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])}]).getD t 0 = _
  exact getD_prefixList_append_last t _

lemma prefixList_getD_eq_a360613 {t i : ℕ} (hi : i < t) :
    (prefixList t).getD i 0 = a360613 (i + 1) := by
  rw [prefixList_getD_mono (n := i + 1) (m := t) (by omega) (by omega)]
  unfold a360613
  simp

lemma getD_le_foldr_max (l : List ℕ) (i : ℕ) :
    l.getD i 0 ≤ l.foldr max 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp [List.foldr]
    | succ k =>
      simp only [List.getD_cons_succ, List.foldr_cons]
      exact le_trans (ih k) (le_max_right a (tl.foldr max 0))

lemma exists_good_append (l : List ℕ) (hl : good l) (hpos : ∀ k : ℕ, k < l.length → 0 < l.getD k 0) :
    ∃ m : ℕ, 0 < m ∧ good (l ++ [m]) := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (l.foldr max 0 + 1)
  have hndvd : ∀ k : ℕ, k < l.length → ¬ p ∣ l.getD k 0 := by
    intro k hk hdvd
    have h1 : 0 < l.getD k 0 := hpos k hk
    have h2 : l.getD k 0 < p := lt_of_le_of_lt (getD_le_foldr_max l k) (by omega)
    exact absurd (Nat.le_of_dvd h1 hdvd) (not_le_of_gt h2)
  have hnotmul : ∀ a b c : ℕ, a < l.length → b < l.length → c < l.length →
      p * l.getD a 0 ≠ l.getD b 0 * l.getD c 0 := by
    intro a b c _ hb hc heq
    have hdvd : p ∣ l.getD b 0 * l.getD c 0 := ⟨l.getD a 0, heq.symm⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hndvd b hb h1
    · exact hndvd c hc h2
  refine ⟨p, hp.pos, ?_⟩
  intro i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
  simp only [List.length_append, List.length_singleton] at hi hj hi' hj'
  by_cases hit : i = l.length
  · subst hit
    have hne_j : j < l.length := by omega
    by_cases hit' : i' = l.length
    · subst hit'
      have hne_j' : j' < l.length := by omega
      rw [getD_append_last, getD_append_left l p j hne_j,
        getD_append_left l p j' hne_j'] at heq
      have hjj' : l.getD j 0 = l.getD j' 0 := Nat.eq_of_mul_eq_mul_left hp.pos heq
      have h0lt : 0 < l.length := by omega
      have h0mul : l.getD 0 0 * l.getD j 0 = l.getD 0 0 * l.getD j' 0 := by rw [hjj']
      have hres := hl 0 j 0 j' h0lt hne_j h0lt hne_j' (by omega) hoj (by omega) hoj' h0mul
      exact ⟨rfl, hres.2⟩
    · have hi'lt : i' < l.length := by omega
      have hj'lt : j' < l.length := by omega
      rw [getD_append_last, getD_append_left l p j hne_j,
        getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
      exact False.elim (hnotmul j i' j' hne_j hi'lt hj'lt heq)
  · have hilt : i < l.length := by omega
    by_cases hjt : j = l.length
    · subst hjt
      by_cases hjt' : j' = l.length
      · subst hjt'
        have hi'lt : i' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_last,
          getD_append_left l p i' hi'lt] at heq
        have hii' : l.getD i 0 = l.getD i' 0 := Nat.eq_of_mul_eq_mul_right hp.pos heq
        by_cases hl1 : 1 < l.length
        · have h1mul : l.getD i 0 * l.getD 1 0 = l.getD i' 0 * l.getD 1 0 := by rw [hii']
          have hres := hl i 1 i' 1 hilt hl1 hi'lt hl1 hei (by omega) hei' (by omega) h1mul
          exact ⟨hres.1, rfl⟩
        · exact ⟨by omega, rfl⟩
      · have hj'lt : j' < l.length := by omega
        have hi'lt : i' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_last,
          getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
        rw [Nat.mul_comm] at heq
        exact False.elim (hnotmul i i' j' hilt hi'lt hj'lt heq)
    · have hjlt : j < l.length := by omega
      by_cases hit' : i' = l.length
      · subst hit'
        have hj'lt : j' < l.length := by omega
        rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
          getD_append_last, getD_append_left l p j' hj'lt] at heq
        exact False.elim (hnotmul j' i j hj'lt hilt hjlt heq.symm)
      · have hi'lt : i' < l.length := by omega
        by_cases hjt' : j' = l.length
        · subst hjt'
          rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
            getD_append_left l p i' hi'lt, getD_append_last] at heq
          rw [Nat.mul_comm (l.getD i' 0) p] at heq
          exact False.elim (hnotmul i' i j hi'lt hilt hjlt heq.symm)
        · have hj'lt : j' < l.length := by omega
          rw [getD_append_left l p i hilt, getD_append_left l p j hjlt,
            getD_append_left l p i' hi'lt, getD_append_left l p j' hj'lt] at heq
          exact hl i j i' j' hilt hjlt hi'lt hj'lt hei hoj hei' hoj' heq

lemma prefixList_good_and_pos (n : ℕ) :
    good (prefixList n) ∧ ∀ k : ℕ, k < n → 0 < (prefixList n).getD k 0 := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j i' j' hi; simp [prefixList] at hi
    · intro k hk; omega
  | succ n ih =>
    obtain ⟨hgood, hpos⟩ := ih
    have hne : {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}.Nonempty :=
      exists_good_append (prefixList n) hgood (by simpa [prefixList_length] using hpos)
    have hmem : sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])} ∈
        {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])} := Nat.sInf_mem hne
    refine ⟨hmem.2, ?_⟩
    intro k hk
    by_cases hkn : k < n
    · rw [prefixList_getD_succ n k hkn]
      exact hpos k hkn
    · have hkeq : k = n := by omega
      rw [hkeq]
      change 0 < (prefixList n ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList n ++ [m])}]).getD n 0
      rw [getD_prefixList_append_last]
      exact hmem.1

lemma prefixList_good (n : ℕ) : good (prefixList n) :=
  (prefixList_good_and_pos n).1

lemma prefixList_pos (n k : ℕ) (hk : k < n) : 0 < (prefixList n).getD k 0 :=
  (prefixList_good_and_pos n).2 k hk

lemma a360613_succ_mem (t : ℕ) :
    0 < a360613 (t + 1) ∧ good (prefixList t ++ [a360613 (t + 1)]) := by
  have hne : {m : ℕ | 0 < m ∧ good (prefixList t ++ [m])}.Nonempty :=
    exists_good_append (prefixList t) (prefixList_good t)
      (by simpa [prefixList_length] using prefixList_pos t)
  rw [a360613_succ_eq]
  exact Nat.sInf_mem hne

lemma a360613_succ_le (t m : ℕ) (hm : 0 < m) (hg : good (prefixList t ++ [m])) :
    a360613 (t + 1) ≤ m := by
  rw [a360613_succ_eq]
  exact Nat.sInf_le ⟨hm, hg⟩

lemma prefixList_one : prefixList 1 = [1] := by
  have h1 : good (prefixList 0 ++ [1]) := by
    intro i j i' j' hi hj _ _ _ hoj
    simp [prefixList] at hj
    omega
  have hne : {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])}.Nonempty := ⟨1, Nat.zero_lt_one, h1⟩
  have hle : sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} ≤ 1 :=
    Nat.sInf_le ⟨Nat.zero_lt_one, h1⟩
  have hpos : 0 < sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} := (Nat.sInf_mem hne).1
  have heq : sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])} = 1 := by omega
  change prefixList 0 ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList 0 ++ [m])}] = [1]
  rw [heq]
  rfl

lemma prefixList_two : prefixList 2 = [1, 1] := by
  have h1 : good (prefixList 1 ++ [1]) := by
    rw [prefixList_one]
    intro i j i' j' hi hj hi' hj' hei hoj hei' hoj' _
    simp at hi hj hi' hj'
    omega
  have hne : {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])}.Nonempty := ⟨1, Nat.zero_lt_one, h1⟩
  have hle : sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} ≤ 1 :=
    Nat.sInf_le ⟨Nat.zero_lt_one, h1⟩
  have hpos : 0 < sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} := (Nat.sInf_mem hne).1
  have heq : sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])} = 1 := by omega
  change prefixList 1 ++ [sInf {m : ℕ | 0 < m ∧ good (prefixList 1 ++ [m])}] = [1, 1]
  rw [heq, prefixList_one]
  rfl

lemma prefixList_getD_zero {t : ℕ} (ht : 2 ≤ t) : (prefixList t).getD 0 0 = 1 := by
  rw [prefixList_getD_mono (n := 2) (m := t) (by omega) ht, prefixList_two]
  rfl

lemma prefixList_getD_one {t : ℕ} (ht : 2 ≤ t) : (prefixList t).getD 1 0 = 1 := by
  rw [prefixList_getD_mono (n := 2) (m := t) (by omega) ht, prefixList_two]
  rfl

private lemma inProd_mono {t s m : ℕ} (hts : t ≤ s) (h : InProd t m) : InProd s m := by
  obtain ⟨i, j, hi, hj, hei, hoj, heq⟩ := h
  refine ⟨i, j, lt_of_lt_of_le hi hts, lt_of_lt_of_le hj hts, hei, hoj, ?_⟩
  rw [prefixList_getD_mono hi hts, prefixList_getD_mono hj hts, heq]

private lemma mex_set_nonempty (t : ℕ) : {m : ℕ | 0 < m ∧ ¬ InProd t m}.Nonempty := by
  let M := (prefixList t).foldr max 0
  refine ⟨M * M + 1, Nat.succ_pos _, ?_⟩
  rintro ⟨i, j, _, _, _, _, heq⟩
  have h1 : (prefixList t).getD i 0 ≤ M := getD_le_foldr_max (prefixList t) i
  have h2 : (prefixList t).getD j 0 ≤ M := getD_le_foldr_max (prefixList t) j
  have hmul : (prefixList t).getD i 0 * (prefixList t).getD j 0 ≤ M * M :=
    Nat.mul_le_mul h1 h2
  omega

private lemma mex_pos (t : ℕ) : 0 < mex t :=
  (Nat.sInf_mem (mex_set_nonempty t)).1

private lemma mex_not_inProd (t : ℕ) : ¬ InProd t (mex t) :=
  (Nat.sInf_mem (mex_set_nonempty t)).2

private lemma lt_mex_inProd {t k : ℕ} (hk0 : 0 < k) (hkm : k < mex t) : InProd t k := by
  by_contra hnot
  have hle : mex t ≤ k := Nat.sInf_le ⟨hk0, hnot⟩
  omega

private lemma mex_le_of_not_inProd {t m : ℕ} (hm0 : 0 < m) (hnot : ¬ InProd t m) : mex t ≤ m :=
  Nat.sInf_le ⟨hm0, hnot⟩

private lemma not_good_append_of_inProd {t k : ℕ} (ht : 2 ≤ t) (hk : InProd t k) :
    ¬ good (prefixList t ++ [k]) := by
  intro hg
  obtain ⟨i, j, hi, hj, hei, hoj, heq⟩ := hk
  have hlen : (prefixList t ++ [k]).length = t + 1 := by simp [prefixList_length]
  by_cases hte : t % 2 = 0
  · have hmul : (prefixList t ++ [k]).getD t 0 * (prefixList t ++ [k]).getD 1 0 =
        (prefixList t ++ [k]).getD i 0 * (prefixList t ++ [k]).getD j 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t k 1 (by omega),
        getD_prefixList_append_left t k i hi,
        getD_prefixList_append_left t k j hj,
        prefixList_getD_one ht, Nat.mul_one, heq]
    have hres := hg t 1 i j (by omega) (by omega) (by omega) (by omega)
      hte (by omega) hei hoj hmul
    omega
  · have hto : t % 2 = 1 := by omega
    have hmul : (prefixList t ++ [k]).getD 0 0 * (prefixList t ++ [k]).getD t 0 =
        (prefixList t ++ [k]).getD i 0 * (prefixList t ++ [k]).getD j 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t k 0 (by omega),
        getD_prefixList_append_left t k i hi,
        getD_prefixList_append_left t k j hj,
        prefixList_getD_zero ht, Nat.one_mul, heq]
    have hres := hg 0 t i j (by omega) (by omega) (by omega) (by omega)
      (by omega) hto hei hoj hmul
    omega

private lemma mex_le_a360613_succ {t : ℕ} (ht : 2 ≤ t) : mex t ≤ a360613 (t + 1) := by
  by_contra hlt
  have h1 : a360613 (t + 1) < mex t := by omega
  have hmem := a360613_succ_mem t
  exact not_good_append_of_inProd ht (lt_mex_inProd hmem.1 h1) hmem.2

private lemma inProd_succ_of_eq {t : ℕ} (ht : 2 ≤ t) : InProd (t + 1) (a360613 (t + 1)) := by
  by_cases hte : t % 2 = 0
  · refine ⟨t, 1, by omega, by omega, hte, by omega, ?_⟩
    rw [prefixList_getD_eq_a360613 (by omega), prefixList_getD_one (by omega), Nat.mul_one]
  · refine ⟨0, t, by omega, by omega, by omega, by omega, ?_⟩
    rw [prefixList_getD_zero (by omega), prefixList_getD_eq_a360613 (by omega), Nat.one_mul]

lemma good_append_even_iff {t m : ℕ} (ht : 2 ≤ t) (hte : t % 2 = 0) (hm : 0 < m) :
    good (prefixList t ++ [m]) ↔
      ∀ i j j' : ℕ, i < t → j < t → j' < t →
        i % 2 = 0 → j % 2 = 1 → j' % 2 = 1 →
        m * (prefixList t).getD j 0 ≠ (prefixList t).getD i 0 * (prefixList t).getD j' 0 := by
  constructor
  · intro hg i j j' hi hj hj' hei hoj hoj' heq
    have hlen : (prefixList t ++ [m]).length = t + 1 := by simp [prefixList_length]
    have hmul : (prefixList t ++ [m]).getD t 0 * (prefixList t ++ [m]).getD j 0 =
        (prefixList t ++ [m]).getD i 0 * (prefixList t ++ [m]).getD j' 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t m j hj,
        getD_prefixList_append_left t m i hi,
        getD_prefixList_append_left t m j' hj', heq]
    have hres := hg t j i j' (by omega) (by omega) (by omega) (by omega)
      hte hoj hei hoj' hmul
    omega
  · intro hno i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
    simp only [List.length_append, List.length_singleton, prefixList_length] at hi hj hi' hj'
    have hjlt : j < t := by omega
    have hj'lt : j' < t := by omega
    by_cases hit : i = t
    · by_cases hit' : i' = t
      · rw [hit, hit', getD_prefixList_append_last,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        have hjj' : (prefixList t).getD j 0 = (prefixList t).getD j' 0 :=
          Nat.eq_of_mul_eq_mul_left hm heq
        have hres := prefixList_good t 0 j 0 j'
          (by rw [prefixList_length]; omega) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; omega) (by rw [prefixList_length]; exact hj'lt)
          (by omega) hoj (by omega) hoj' (by rw [hjj'])
        exact ⟨by omega, hres.2⟩
      · have hi'lt : i' < t := by omega
        rw [hit, getD_prefixList_append_last,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i' j j' hi'lt hjlt hj'lt hei' hoj hoj' heq)
    · have hilt : i < t := by omega
      by_cases hit' : i' = t
      · rw [hit', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i j' j hilt hj'lt hjlt hei hoj' hoj heq.symm)
      · have hi'lt : i' < t := by omega
        rw [getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact prefixList_good t i j i' j'
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; exact hj'lt)
          hei hoj hei' hoj' heq

lemma good_append_odd_iff {t m : ℕ} (ht : 2 ≤ t) (hto : t % 2 = 1) (hm : 0 < m) :
    good (prefixList t ++ [m]) ↔
      ∀ i i' j : ℕ, i < t → i' < t → j < t →
        i % 2 = 0 → i' % 2 = 0 → j % 2 = 1 →
        (prefixList t).getD i 0 * m ≠ (prefixList t).getD i' 0 * (prefixList t).getD j 0 := by
  constructor
  · intro hg i i' j hi hi' hj hei hei' hoj heq
    have hlen : (prefixList t ++ [m]).length = t + 1 := by simp [prefixList_length]
    have hmul : (prefixList t ++ [m]).getD i 0 * (prefixList t ++ [m]).getD t 0 =
        (prefixList t ++ [m]).getD i' 0 * (prefixList t ++ [m]).getD j 0 := by
      rw [getD_prefixList_append_last,
        getD_prefixList_append_left t m i hi,
        getD_prefixList_append_left t m i' hi',
        getD_prefixList_append_left t m j hj, heq]
    have hres := hg i t i' j (by omega) (by omega) (by omega) (by omega)
      hei hto hei' hoj hmul
    omega
  · intro hno i j i' j' hi hj hi' hj' hei hoj hei' hoj' heq
    simp only [List.length_append, List.length_singleton, prefixList_length] at hi hj hi' hj'
    have hilt : i < t := by omega
    have hi'lt : i' < t := by omega
    by_cases hjt : j = t
    · by_cases hjt' : j' = t
      · rw [hjt, hjt', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m i' hi'lt] at heq
        have hii' : (prefixList t).getD i 0 = (prefixList t).getD i' 0 :=
          Nat.eq_of_mul_eq_mul_right hm heq
        have hres := prefixList_good t i 1 i' 1
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; omega)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; omega)
          hei (by omega) hei' (by omega) (by rw [hii'])
        exact ⟨hres.1, by omega⟩
      · have hj'lt : j' < t := by omega
        rw [hjt, getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact False.elim (hno i i' j' hilt hi'lt hj'lt hei hei' hoj' heq)
    · have hjlt : j < t := by omega
      by_cases hjt' : j' = t
      · rw [hjt', getD_prefixList_append_last,
          getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt] at heq
        exact False.elim (hno i' i j hi'lt hilt hjlt hei' hei hoj heq.symm)
      · have hj'lt : j' < t := by omega
        rw [getD_prefixList_append_left t m i hilt,
          getD_prefixList_append_left t m j hjlt,
          getD_prefixList_append_left t m i' hi'lt,
          getD_prefixList_append_left t m j' hj'lt] at heq
        exact prefixList_good t i j i' j'
          (by rw [prefixList_length]; exact hilt) (by rw [prefixList_length]; exact hjlt)
          (by rw [prefixList_length]; exact hi'lt) (by rw [prefixList_length]; exact hj'lt)
          hei hoj hei' hoj' heq

/-- If `prefixList s` extends to a unique factorization `U * V = N_{>0}`, then `mex s`
must belong to `U` or `V`. -/
private lemma mex_mem_U_or_V {s : ℕ} (hs : 2 ≤ s) {U V : Set ℕ}
    (hUpos : ∀ u ∈ U, 0 < u) (hVpos : ∀ v ∈ V, 0 < v)
    (hO : ∀ i : ℕ, i < s → i % 2 = 0 → (prefixList s).getD i 0 ∈ U)
    (hE : ∀ j : ℕ, j < s → j % 2 = 1 → (prefixList s).getD j 0 ∈ V)
    (huniq : ∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m) :
    mex s ∈ U ∨ mex s ∈ V := by
  have h1U : 1 ∈ U := by
    rw [← prefixList_getD_zero hs]
    exact hO 0 (by omega) (by omega)
  have h1V : 1 ∈ V := by
    rw [← prefixList_getD_one hs]
    exact hE 1 (by omega) (by omega)
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, _⟩ := huniq (mex s) (mex_pos s)
  dsimp at hu hv huv
  have hu0 : 0 < u := hUpos u hu
  have hv0 : 0 < v := hVpos v hv
  by_cases hu1 : u = 1
  · right
    rw [hu1, Nat.one_mul] at huv
    rwa [← huv]
  · by_cases hv1 : v = 1
    · left
      rw [hv1, Nat.mul_one] at huv
      rwa [← huv]
    · exfalso
      have hu2 : 2 ≤ u := by omega
      have hv2 : 2 ≤ v := by omega
      have hult : u < mex s := by nlinarith
      have hvlt : v < mex s := by nlinarith
      obtain ⟨i, j, hi, hj, hei, hoj, hij⟩ := lt_mex_inProd hu0 hult
      have huniq_u : ((prefixList s).getD i 0, (prefixList s).getD j 0) = (u, 1) :=
        (huniq u hu0).unique ⟨hO i hi hei, hE j hj hoj, hij⟩ ⟨hu, h1V, Nat.mul_one u⟩
      have hui : (prefixList s).getD i 0 = u := congrArg Prod.fst huniq_u
      obtain ⟨i', j', hi', hj', hei', hoj', hij'⟩ := lt_mex_inProd hv0 hvlt
      have huniq_v : ((prefixList s).getD i' 0, (prefixList s).getD j' 0) = (1, v) :=
        (huniq v hv0).unique ⟨hO i' hi' hei', hE j' hj' hoj', hij'⟩ ⟨h1U, hv, Nat.one_mul v⟩
      have hvj' : (prefixList s).getD j' 0 = v := congrArg Prod.snd huniq_v
      exact mex_not_inProd s ⟨i, j', hi, hj', hei, hoj', by rw [hui, hvj', huv]⟩

/-- Two-step least-missing theorem: if `prefixList (t + 1)` is extendable, then `mex t`
appears in the product table within at most two steps. -/
private lemma mex_lt_mex_add_two {t : ℕ} (ht : 2 ≤ t) (hext : Extendable (t + 1)) :
    mex t < mex (t + 2) := by
  have hcover : InProd (t + 2) (mex t) → mex t < mex (t + 2) := by
    intro hmem
    by_contra hle
    have hlt_or_eq : mex (t + 2) < mex t ∨ mex (t + 2) = mex t := by omega
    rcases hlt_or_eq with hlt | heq
    · exact mex_not_inProd (t + 2)
        (inProd_mono (by omega : t ≤ t + 2) (lt_mex_inProd (mex_pos (t + 2)) hlt))
    · exact mex_not_inProd (t + 2) (heq ▸ hmem)
  apply hcover
  have hge : mex t ≤ a360613 (t + 1) := mex_le_a360613_succ ht
  by_cases heq : a360613 (t + 1) = mex t
  · exact inProd_mono (by omega : t + 1 ≤ t + 2) (heq ▸ inProd_succ_of_eq ht)
  · have hlt : mex t < a360613 (t + 1) := by omega
    have hnot_good : ¬ good (prefixList t ++ [mex t]) := by
      intro hg
      have := a360613_succ_le t (mex t) (mex_pos t) hg
      omega
    have hnot_in : ¬ InProd (t + 1) (mex t) := by
      rintro ⟨i, j, hi, hj, hei, hoj, hij⟩
      by_cases hit : i < t
      · by_cases hjt : j < t
        · rw [prefixList_getD_succ t i hit, prefixList_getD_succ t j hjt] at hij
          exact mex_not_inProd t ⟨i, j, hit, hjt, hei, hoj, hij⟩
        · have hjeq : j = t := by omega
          have hi_pos : 1 ≤ (prefixList (t + 1)).getD i 0 := prefixList_pos (t + 1) i hi
          have hj_eq : (prefixList (t + 1)).getD j 0 = a360613 (t + 1) := by
            rw [hjeq, prefixList_getD_eq_a360613 (by omega)]
          rw [hj_eq] at hij
          have hmul : a360613 (t + 1) ≤ (prefixList (t + 1)).getD i 0 * a360613 (t + 1) :=
            Nat.le_mul_of_pos_left _ hi_pos
          omega
      · have hieq : i = t := by omega
        have hj_pos : 1 ≤ (prefixList (t + 1)).getD j 0 := prefixList_pos (t + 1) j hj
        have hi_eq : (prefixList (t + 1)).getD i 0 = a360613 (t + 1) := by
          rw [hieq, prefixList_getD_eq_a360613 (by omega)]
        rw [hi_eq] at hij
        have hmul : a360613 (t + 1) ≤ a360613 (t + 1) * (prefixList (t + 1)).getD j 0 :=
          Nat.le_mul_of_pos_right _ hj_pos
        omega
    have hmex_eq : mex (t + 1) = mex t := by
      apply le_antisymm
      · exact mex_le_of_not_inProd (mex_pos t) hnot_in
      · by_contra hlt2
        exact mex_not_inProd (t + 1)
          (inProd_mono (by omega : t ≤ t + 1) (lt_mex_inProd (mex_pos (t + 1)) (by omega)))
    obtain ⟨U, V, hUpos, hVpos, hO, hE, huniq⟩ := hext
    have hUV : mex t ∈ U ∨ mex t ∈ V := by
      have htmp := mex_mem_U_or_V (by omega : 2 ≤ t + 1) hUpos hVpos hO hE huniq
      rwa [hmex_eq] at htmp
    by_cases hte : t % 2 = 0
    · have hnotU : mex t ∉ U := by
        intro hmU
        apply hnot_good
        rw [good_append_even_iff ht hte (mex_pos t)]
        intro i j j' hi hj hj' hei hoj hoj' heq'
        have hiU : (prefixList t).getD i 0 ∈ U := by
          rw [← prefixList_getD_succ t i hi]
          exact hO i (by omega) hei
        have hjV : (prefixList t).getD j 0 ∈ V := by
          rw [← prefixList_getD_succ t j hj]
          exact hE j (by omega) hoj
        have hj'V : (prefixList t).getD j' 0 ∈ V := by
          rw [← prefixList_getD_succ t j' hj']
          exact hE j' (by omega) hoj'
        have hprod_pos : 0 < mex t * (prefixList t).getD j 0 :=
          Nat.mul_pos (mex_pos t) (prefixList_pos t j hj)
        have hpair : (mex t, (prefixList t).getD j 0) =
            ((prefixList t).getD i 0, (prefixList t).getD j' 0) :=
          (huniq _ hprod_pos).unique ⟨hmU, hjV, rfl⟩ ⟨hiU, hj'V, heq'.symm⟩
        have hmi : mex t = (prefixList t).getD i 0 := congrArg Prod.fst hpair
        exact mex_not_inProd t ⟨i, 1, hi, by omega, hei, by omega,
          by rw [prefixList_getD_one ht, Nat.mul_one, hmi]⟩
      have hmV : mex t ∈ V := hUV.resolve_left hnotU
      have hgood_next : good (prefixList (t + 1) ++ [mex t]) := by
        rw [good_append_odd_iff (by omega) (by omega) (mex_pos t)]
        intro i i' j hi hi' hj hei hei' hoj heq'
        have hprod_pos : 0 < (prefixList (t + 1)).getD i 0 * mex t :=
          Nat.mul_pos (prefixList_pos (t + 1) i hi) (mex_pos t)
        have hpair : ((prefixList (t + 1)).getD i 0, mex t) =
            ((prefixList (t + 1)).getD i' 0, (prefixList (t + 1)).getD j 0) :=
          (huniq _ hprod_pos).unique
            ⟨hO i hi hei, hmV, rfl⟩ ⟨hO i' hi' hei', hE j hj hoj, heq'.symm⟩
        have hmj : mex t = (prefixList (t + 1)).getD j 0 := congrArg Prod.snd hpair
        exact hnot_in ⟨0, j, by omega, hj, by omega, hoj,
          by rw [prefixList_getD_zero (by omega), Nat.one_mul, hmj]⟩
      have ha_eq : a360613 (t + 2) = mex t := by
        apply le_antisymm
        · exact a360613_succ_le (t + 1) (mex t) (mex_pos t) hgood_next
        · have hle' := mex_le_a360613_succ (t := t + 1) (by omega)
          rwa [hmex_eq] at hle'
      exact ha_eq ▸ inProd_succ_of_eq (t := t + 1) (by omega)
    · have hto : t % 2 = 1 := by omega
      have hnotV : mex t ∉ V := by
        intro hmV
        apply hnot_good
        rw [good_append_odd_iff ht hto (mex_pos t)]
        intro i i' j hi hi' hj hei hei' hoj heq'
        have hiU : (prefixList t).getD i 0 ∈ U := by
          rw [← prefixList_getD_succ t i hi]
          exact hO i (by omega) hei
        have hi'U : (prefixList t).getD i' 0 ∈ U := by
          rw [← prefixList_getD_succ t i' hi']
          exact hO i' (by omega) hei'
        have hjV : (prefixList t).getD j 0 ∈ V := by
          rw [← prefixList_getD_succ t j hj]
          exact hE j (by omega) hoj
        have hprod_pos : 0 < (prefixList t).getD i 0 * mex t :=
          Nat.mul_pos (prefixList_pos t i hi) (mex_pos t)
        have hpair : ((prefixList t).getD i 0, mex t) =
            ((prefixList t).getD i' 0, (prefixList t).getD j 0) :=
          (huniq _ hprod_pos).unique ⟨hiU, hmV, rfl⟩ ⟨hi'U, hjV, heq'.symm⟩
        have hmj : mex t = (prefixList t).getD j 0 := congrArg Prod.snd hpair
        exact mex_not_inProd t ⟨0, j, by omega, hj, by omega, hoj,
          by rw [prefixList_getD_zero ht, Nat.one_mul, hmj]⟩
      have hmU : mex t ∈ U := hUV.resolve_right hnotV
      have hgood_next : good (prefixList (t + 1) ++ [mex t]) := by
        rw [good_append_even_iff (by omega) (by omega) (mex_pos t)]
        intro i j j' hi hj hj' hei hoj hoj' heq'
        have hprod_pos : 0 < mex t * (prefixList (t + 1)).getD j 0 :=
          Nat.mul_pos (mex_pos t) (prefixList_pos (t + 1) j hj)
        have hpair : (mex t, (prefixList (t + 1)).getD j 0) =
            ((prefixList (t + 1)).getD i 0, (prefixList (t + 1)).getD j' 0) :=
          (huniq _ hprod_pos).unique
            ⟨hmU, hE j hj hoj, rfl⟩ ⟨hO i hi hei, hE j' hj' hoj', heq'.symm⟩
        have hmi : mex t = (prefixList (t + 1)).getD i 0 := congrArg Prod.fst hpair
        exact hnot_in ⟨i, 1, hi, by omega, hei, by omega,
          by rw [prefixList_getD_one (by omega), Nat.mul_one, hmi]⟩
      have ha_eq : a360613 (t + 2) = mex t := by
        apply le_antisymm
        · exact a360613_succ_le (t + 1) (mex t) (mex_pos t) hgood_next
        · have hle' := mex_le_a360613_succ (t := t + 1) (by omega)
          rwa [hmex_eq] at hle'
      exact ha_eq ▸ inProd_succ_of_eq (t := t + 1) (by omega)

private lemma extendable_all (h1 : H1) (h2 : H2) (t : ℕ) (ht : 2 ≤ t) : Extendable t := by
  have hmain : ∀ k : ℕ, Extendable (k + 2) ∧ ∀ s : ℕ, 2 ≤ s → s < k + 2 → a360613 (s + 1) < 2 * mex s := by
    intro k
    induction k with
    | zero =>
      refine ⟨h1 2 le_rfl (fun s hs hlt => by omega), fun s hs hlt => by omega⟩
    | succ k ih =>
      have hbound : ∀ s : ℕ, 2 ≤ s → s < k + 3 → a360613 (s + 1) < 2 * mex s := by
        intro s hs hlt
        by_cases hlt' : s < k + 2
        · exact ih.2 s hs hlt'
        · have hseq : s = k + 2 := by omega
          subst hseq
          exact h2 (k + 2) (by omega) ih.1
      exact ⟨h1 (k + 3) (by omega) hbound, hbound⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact (hmain k).1

private lemma inProd_implies_A {t m : ℕ} (h : InProd t m) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ A n k = m := by
  obtain ⟨i, j, hi, hj, hei, hoj, heq⟩ := h
  refine ⟨i / 2 + 1, j / 2 + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  unfold A
  have h2n : 2 * (i / 2 + 1) - 1 = i + 1 := by omega
  have h2k : 2 * (j / 2 + 1) = j + 1 := by omega
  rw [h2n, h2k, ← prefixList_getD_eq_a360613 hi, ← prefixList_getD_eq_a360613 hj, heq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360633.main := by
  intro h1 h2 m hm
  have hm_lt : ∀ r : ℕ, r < mex (2 * r + 2) := by
    intro r
    induction r with
    | zero => exact mex_pos 2
    | succ r ih =>
      have hstep : mex (2 * r + 2) < mex (2 * r + 4) :=
        mex_lt_mex_add_two (by omega) (extendable_all h1 h2 (2 * r + 3) (by omega))
      have : 2 * (r + 1) + 2 = 2 * r + 4 := by omega
      rw [this]
      omega
  exact inProd_implies_A (lt_mex_inProd hm (hm_lt m))

end OMA.R_oeis_a360633_R1
