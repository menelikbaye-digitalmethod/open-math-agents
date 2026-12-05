import OMAStatements.S_oeis_a360633

/-! A prime barrier and an exponent-digit reduction for Rémy Sigrist's greedy
multiplication table. Prefix and collision lemmas adapted from @pankovpv,
PR 156351 (6dad33014f182e2ddc404b8aaff4306f427f4a10). The finite-face
factorization theorem of Rao, Yang and Zhang, arXiv:2005.09204, Theorem 6.1,
motivates the digit properties. Their application as sufficient conditions below
is proved directly. -/

namespace OMA.R_oeis_a360633_R2
open OMA.S_oeis_a360633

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

theorem term_pos (i : ℕ) : 0 < (a360613 (i+1)) := (a360613_succ_mem i).1
theorem term_zero : (a360613 (0+1)) = 1 := by
  rw [← prefixList_getD_eq_a360613 (t := 2) (i := 0) (by decide)]
  exact prefixList_getD_zero le_rfl
theorem term_one : (a360613 (1+1)) = 1 := by
  rw [← prefixList_getD_eq_a360613 (t := 2) (i := 1) (by decide)]
  exact prefixList_getD_one le_rfl

theorem unique_product {i j k l : ℕ} (hi : i%2=0) (hj : j%2=1)
    (hk : k%2=0) (hl : l%2=1) (eq : (a360613 (i+1)) * (a360613 (j+1)) = (a360613 (k+1)) * (a360613 (l+1))) :
    i=k ∧ j=l := by
  let t := i+j+k+l+2
  have bounds (v : ℕ) (hv : v<t) : v<(prefixList t).length := by simpa [prefixList_length]
  apply prefixList_good t i j k l (bounds _ (by dsimp [t]; omega))
    (bounds _ (by dsimp [t]; omega)) (bounds _ (by dsimp [t]; omega))
    (bounds _ (by dsimp [t]; omega)) hi hj hk hl
  simpa only [prefixList_getD_eq_a360613 (t:=t) (i:=i) (by dsimp [t]; omega),
    prefixList_getD_eq_a360613 (t:=t) (i:=j) (by dsimp [t]; omega),
    prefixList_getD_eq_a360613 (t:=t) (i:=k) (by dsimp [t]; omega),
    prefixList_getD_eq_a360613 (t:=t) (i:=l) (by dsimp [t]; omega)] using eq

/-- Apart from the two initial ones, both axes together have distinct entries. -/
theorem term_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : (a360613 (i+1)) = (a360613 (j+1))) : i=j := by
  by_cases ei : i%2=0 <;> by_cases ej : j%2=0
  · exact (unique_product ei (by decide : 1%2=1) ej (by decide : 1%2=1)
      (congrArg (· * (a360613 (1+1))) he)).1
  · have eq : (a360613 (i+1)) * (a360613 (1+1)) = (a360613 (0+1)) * (a360613 (j+1)) := by simpa [term_zero,term_one]
    have hh := unique_product ei (by decide) (by decide) (by omega) eq
    omega
  · have eq : (a360613 (0+1)) * (a360613 (i+1)) = (a360613 (j+1)) * (a360613 (1+1)) := by simpa [term_zero,term_one]
    have hh := unique_product (by decide) (by omega) ej (by decide) eq
    omega
  · exact (unique_product (by decide : 0%2=0) (by omega) (by decide : 0%2=0) (by omega)
      (congrArg ((a360613 (0+1)) * ·) he)).2

/-- A prime absent from every preceding factor can be appended on either turn. -/
theorem fresh_prime_le {p t : ℕ} (hp : p.Prime) (ht : 2≤t)
    (fresh : ∀ i<t, ¬ p ∣ (a360613 (i+1))) : (a360613 (t+1)) ≤ p := by
  have nod {i j : ℕ} (hi : i<t) (hj : j<t) :
      ¬ p ∣ (prefixList t).getD i 0 * (prefixList t).getD j 0 := by
    rw [prefixList_getD_eq_a360613 hi,prefixList_getD_eq_a360613 hj]
    exact fun hd => (hp.dvd_mul.mp hd).elim (fresh i hi) (fresh j hj)
  apply a360613_succ_le t p hp.pos
  by_cases et : t%2=0
  · apply (good_append_even_iff ht et hp.pos).2
    intro i j k hi _ hk _ _ _ eq
    exact nod hi hk (eq ▸ dvd_mul_right p _)
  · apply (good_append_odd_iff ht (by omega) hp.pos).2
    intro i j k _ hj hk _ _ _ eq
    exact nod hj hk (eq ▸ dvd_mul_left p _)

/-- In zero-based indexing, every prime is first attained by index p, and
every preceding entry is strictly smaller. -/
theorem prime_barrier {p : ℕ} (hp : p.Prime) :
    ∃ t ≤ p, (a360613 (t+1)) = p ∧ ∀ i<t, (a360613 (i+1)) < p := by
  classical
  have cross : ∃ t : ℕ, t≤p ∧ p≤(a360613 (t+1)) := by
    by_contra! h
    let f (i : Fin p) : Fin (p-1) :=
      ⟨(a360613 ((i.val+1)+1))-1,by have ht := h (i.val+1) (by omega); have hiPos := term_pos (i.val+1); omega⟩
    have inj : Function.Injective f := by
      intro i j eq
      have hh := congrArg Fin.val eq
      change (a360613 ((i.val+1)+1))-1 = (a360613 ((j.val+1)+1))-1 at hh
      have hiPos := term_pos (i.val+1)
      have hjPos := term_pos (j.val+1)
      have hx := term_inj (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) (by omega)
      exact Fin.ext (by omega)
    have small := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at small
    have := hp.two_le
    omega
  let t := Nat.find cross
  obtain ⟨htp,hge⟩ := Nat.find_spec cross
  change t ≤ p at htp
  change p ≤ (a360613 (t+1)) at hge
  have prior (i : ℕ) (hi : i<t) : (a360613 (i+1)) < p := by
    have hn := Nat.find_min cross hi
    exact lt_of_not_ge (fun h => hn ⟨by omega,h⟩)
  have ht : 2≤t := by
    have hh := hp.two_le
    by_contra! hz
    interval_cases t <;> simp [term_zero,term_one] at hge <;> omega
  have le := fresh_prime_le hp ht (fun i hi hd => (prior i hi).not_ge (Nat.le_of_dvd (term_pos i) hd))
  exact ⟨t,htp,le.antisymm hge,prior⟩

private theorem core_digits (m : ℕ) (hm : 0 < m) :
    ∃ v i j k l : ℕ, 0 < v ∧ (fun v : ℕ => ∃ a b c d u : ℕ, u.Coprime 210 ∧ v = 8^a * 9^b * 25^c * 49^d * u) v ∧ i<3 ∧ j<2 ∧ k<2 ∧ l<2 ∧
      m = v*(2^i*7^j)*(3^k*5^l) := by
  obtain ⟨e,x,hx,h₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hx0 : x ≠ 0 := by intro he; simp [he] at h₁; omega
  obtain ⟨f,y,hy,h₂⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 3 (by decide)
  have hy0 : y ≠ 0 := by intro he; simp [he] at h₂; omega
  obtain ⟨g,z,hz,h₃⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy0 5 (by decide)
  have hz0 : z ≠ 0 := by intro he; simp [he] at h₃; omega
  obtain ⟨h,u,hu,h₄⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz0 7 (by decide)
  have hu0 : 0 < u := by
    by_contra! he
    have huZ : u=0 := by omega
    simp [huZ] at h₄
    exact hz0 h₄
  have uz : u ∣ z := h₄ ▸ dvd_mul_left _ _
  have uy : u ∣ y := uz.trans (h₃ ▸ dvd_mul_left _ _)
  have ux : u ∣ x := uy.trans (h₂ ▸ dvd_mul_left _ _)
  have cop : u.Coprime 210 := by
    change u.Coprime (2*3*5*7)
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (fun v => hx (v.trans ux))).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr (fun v => hy (v.trans uy))).symm⟩,
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun v => hz (v.trans uz))).symm⟩,
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hu).symm⟩
  let v := 8^(e/3)*9^(f/2)*25^(g/2)*49^(h/2)*u
  refine ⟨v,e%3,h%2,f%2,g%2,by dsimp [v]; positivity,
    ⟨e/3,f/2,g/2,h/2,u,cop,rfl⟩,by omega,by omega,by omega,by omega,?_⟩
  have split (p a r : ℕ) : p^a = (p^r)^(a/r)*p^(a%r) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod]
  rw [h₁,h₂,h₃,h₄,split 2 e 3,split 3 f 2,split 5 g 2,split 7 h 2]
  dsimp [v]
  ring

/-- Normalized row factors absorb the low base-three exponent digit at 2 and
the low base-two exponent digit at 7. -/
def H1 : Prop :=
  let core := (fun v : ℕ => ∃ a b c d u : ℕ, u.Coprime 210 ∧ v = 8^a * 9^b * 25^c * 49^d * u)
  ∀ r : ℕ, 0 < r → core (a360613 (2*r-1)) →
    ∀ i j : ℕ, i<3 → j<2 → ∃ s : ℕ, 0 < s ∧
      a360613 (2*s-1) = a360613 (2*r-1)*(2^i*7^j)

/-- Normalized column factors absorb the low exponent digits at 3 and 5. -/
def H2 : Prop :=
  let core := (fun v : ℕ => ∃ a b c d u : ℕ, u.Coprime 210 ∧ v = 8^a * 9^b * 25^c * 49^d * u)
  ∀ c : ℕ, 0 < c → core (a360613 (2*c)) →
    ∀ k l : ℕ, k<2 → l<2 → ∃ s : ℕ, 0 < s ∧
      a360613 (2*s) = a360613 (2*c)*(3^k*5^l)

/-- Cover the normalized composite integers inside the normalized subtable.
The exponents at 2,3,5,7 must be multiples of 3,2,2,2 respectively. -/
def H3 : Prop :=
  let core := (fun v : ℕ => ∃ a b c d u : ℕ, u.Coprime 210 ∧ v = 8^a * 9^b * 25^c * 49^d * u)
  ∀ v : ℕ, 1 < v → ¬ v.Prime → core v →
    ∃ r c : ℕ, 0 < r ∧ 0 < c ∧ core (a360613 (2*r-1)) ∧ core (a360613 (2*c)) ∧ A r c = v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a360633.main := by
  intro rows cols composites m hm
  let core := (fun v : ℕ => ∃ a b c d u : ℕ, u.Coprime 210 ∧ v = 8^a * 9^b * 25^c * 49^d * u)
  obtain ⟨v,i,j,k,l,hv,hn,hi,hj,hk,hl,heq⟩ := core_digits m hm
  have one : core 1 := ⟨0,0,0,0,1,by decide,by decide⟩
  have firstRow : a360613 (2*1-1) = 1 := term_zero
  have firstCol : a360613 (2*1) = 1 := term_one
  have repr : ∃ r c : ℕ, 0<r ∧ 0<c ∧ core (a360613 (2*r-1)) ∧
      core (a360613 (2*c)) ∧ A r c = v := by
    by_cases hv1 : v=1
    · subst v
      exact ⟨1,1,by decide,by decide,(by rw [firstRow]; exact one),(by rw [firstCol]; exact one),by simp only [A,firstRow,firstCol,Nat.mul_one]⟩
    by_cases prime : v.Prime
    · obtain ⟨t,_,ht,_⟩ := prime_barrier prime
      by_cases parity : t%2=0
      · have eq : 2*(t/2+1)-1=t+1 := by omega
        exact ⟨t/2+1,1,by omega,by decide,by rwa [eq,ht],(by rw [firstCol]; exact one),
          by simp only [A,eq,ht,firstCol,Nat.mul_one]⟩
      · have eq : 2*(t/2+1)=t+1 := by omega
        exact ⟨1,t/2+1,by decide,by omega,(by rw [firstRow]; exact one),by rwa [eq,ht],
          by simp only [A,eq,ht,firstRow,Nat.one_mul]⟩
    exact composites v (by omega) prime hn
  obtain ⟨r,c,hr,hc,hrn,hcn,hprod⟩ := repr
  obtain ⟨R,hR,rEq⟩ := rows r hr hrn i j hi hj
  obtain ⟨C,hC,cEq⟩ := cols c hc hcn k l hk hl
  exact ⟨R,C,hR,hC,by unfold A at hprod ⊢; rw [rEq,cEq,heq,← hprod]; ring⟩

end OMA.R_oeis_a360633_R2
