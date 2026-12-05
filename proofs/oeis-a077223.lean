import OMAStatements.S_oeis_a077223

/-!
# A077223: infinitely many greedy squarefree eight-term streaks

Proof by translated squarefree patterns, a sparse-center sieve, analytic
overshoot/lag envelopes, and a kernel-checked finite contraction certificate.
All finite checks use decide +kernel. No additional axioms.
-/

namespace A077223

/- Exact definitions of statements/oeis-a077223.lean, with no admitted main. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | j + 1 =>
    let L := terms j
    L ++ [sInf {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ m % 2 = j % 2 ∧ Squarefree (L.getLast! + m)}]

noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

def Goal : Prop := {i : ℕ | 1 ≤ i ∧ ∀ t < 8, a (i + t) = a i + t}.Infinite

def Candidates (j : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ∉ terms j ∧ m % 2 = j % 2 ∧ Squarefree ((terms j).getLast! + m)}

noncomputable def next (j : ℕ) : ℕ := sInf (Candidates j)

lemma terms_succ (j : ℕ) : terms (j+1) = terms j ++ [next j] := rfl

lemma len (j : ℕ) : (terms j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms_succ, ih]

lemma last_succ (j : ℕ) : (terms (j+1)).getLast! = next j := by
  rw [terms_succ]
  simp

lemma a_eq_last (j : ℕ) : a (j+1) = (terms j).getLast! := by
  have h : j < (terms j).length := by rw [len]; omega
  rw [List.getLast!_eq_getElem!, len]
  simp only [Nat.add_sub_cancel]
  simp [a, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]

lemma candidates_nonempty (j : ℕ)
    (hpar : (terms j).getLast! % 2 = (j+1)%2) :
    (Candidates j).Nonempty := by
  classical
  let L := terms j
  let x := L.getLast!
  let B := L.sum + x + 3
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes B
  have hpx : x < p := by dsimp [B] at hpB; omega
  have hp2 : p ≠ 2 := by dsimp [B] at hpB; omega
  have hpo : p % 2 = 1 := by
    obtain ⟨z,hz⟩ := hp.odd_of_ne_two hp2
    omega
  have hsf : Squarefree p := (Nat.prime_iff.mp hp).squarefree
  refine ⟨p-x, ?_⟩
  simp only [Candidates, Set.mem_setOf_eq]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hm
    have hh : p-x ≤ L.sum := List.le_sum_of_mem hm
    dsimp [B] at hpB
    omega
  · change (p-x) % 2 = j % 2
    change x % 2 = (j+1)%2 at hpar
    omega
  · change Squarefree (x+(p-x))
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hpx)]

lemma parity_last (j : ℕ) : (terms j).getLast! % 2 = (j+1)%2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := Nat.sInf_mem (candidates_nonempty j ih)
    change next j ∈ Candidates j at h
    have hmod := h.2.2.1
    rw [last_succ]
    omega

lemma next_mem (j : ℕ) : next j ∈ Candidates j :=
  Nat.sInf_mem (candidates_nonempty j (parity_last j))

lemma next_le (j m : ℕ) (h : m ∈ Candidates j) : next j ≤ m :=
  Nat.sInf_le h

lemma a_succ_succ (j : ℕ) : a (j+2) = next j := by
  rw [show j+2 = (j+1)+1 by omega, a_eq_last, last_succ]

lemma adjacency_squarefree (n : ℕ) (hn : 1 ≤ n) : Squarefree (a n + a (n+1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  rw [a_eq_last, show j+1+1 = j+2 by omega, a_succ_succ]
  exact (next_mem j).2.2.2

lemma nodup_terms (j : ℕ) : (terms j).Nodup := by
  induction j with
  | zero => simp [terms]
  | succ j ih =>
    rw [terms_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro m hm b hb hmb
    have he : b = next j := by simpa using hb
    exact (next_mem j).2.1 (by simpa [← he, ← hmb] using hm)

lemma no_ten (i : ℕ) (hi : 1 ≤ i) :
    ¬ (∀ t < 10, a (i+t) = a i + t) := by
  intro h
  let r := (9 - (2 * a i + 1) % 9) % 9
  let t := (5*r)%9
  have ht : t < 9 := Nat.mod_lt _ (by decide)
  have hd : 9 ∣ 2*a i+2*t+1 := by
    dsimp [t,r]
    omega
  have hs := adjacency_squarefree (i+t) (by omega)
  have h1 := h t (by omega)
  have h2 := h (t+1) (by omega)
  rw [h1, show i+t+1 = i+(t+1) by omega, h2] at hs
  have h3 := (Nat.squarefree_iff_prime_squarefree.mp hs) 3 (by decide)
  apply h3
  convert hd using 1 <;> omega

lemma eight_start_residue (i : ℕ) (hi : 1 ≤ i)
    (h : ∀ t < 8, a (i+t) = a i+t) :
    a i % 9 = 5 ∨ a i % 9 = 6 := by
  let r := (9 - (2*a i+1)%9)%9
  let t := (5*r)%9
  have ht : t < 9 := Nat.mod_lt _ (by decide)
  have hd : 9 ∣ 2*a i+2*t+1 := by
    dsimp [t,r]
    omega
  have ht7 : 7 ≤ t := by
    by_contra! hlt
    have hs := adjacency_squarefree (i+t) (by omega)
    rw [h t (by omega), show i+t+1 = i+(t+1) by omega, h (t+1) (by omega)] at hs
    have h3 := (Nat.squarefree_iff_prime_squarefree.mp hs) 3 (by decide)
    apply h3
    convert hd using 1 <;> omega
  have hmd := Nat.dvd_iff_mod_eq_zero.mp hd
  have ht78 : t = 7 ∨ t = 8 := by omega
  rcases ht78 with h7 | h8
  · rw [h7] at hmd
    omega
  · rw [h8] at hmd
    omega

/-- A complete prefix ending at its largest value forces a streak if the
    seven succeeding odd sums are squarefree. -/
lemma clean_step (j : ℕ) (hclean : ∀ m, m ∈ terms j ↔ 1 ≤ m ∧ m ≤ j+1)
    (hlast : (terms j).getLast! = j+1)
    (hs : Squarefree ((j+1)+(j+2))) :
    next j = j+2 := by
  have hm : j+2 ∈ Candidates j := by
    simp only [Candidates, Set.mem_setOf_eq, hclean, hlast]
    exact ⟨by omega, by omega, by omega, hs⟩
  have hle := next_le j (j+2) hm
  have hge : j+2 ≤ next j := by
    have hn := next_mem j
    have hx := hn.1
    have hnot := hn.2.1
    rw [hclean] at hnot
    omega
  omega

lemma clean_streak (j : ℕ)
    (hclean : ∀ m, m ∈ terms j ↔ 1 ≤ m ∧ m ≤ j+1)
    (hlast : (terms j).getLast! = j+1)
    (hs : ∀ t < 7, Squarefree (2*(j+1+t)+1)) :
    ∀ t < 8, a (j+1+t) = j+1+t := by
  have aux : ∀ t ≤ 7, (∀ m, m ∈ terms (j+t) ↔ 1 ≤ m ∧ m ≤ j+t+1) ∧
      (terms (j+t)).getLast! = j+t+1 := by
    intro t
    induction t with
    | zero => simpa using And.intro hclean hlast
    | succ t ih =>
      intro hlt
      obtain ⟨hmem,hend⟩ := ih (by omega)
      have hsf := hs t (by omega)
      have hn := clean_step (j+t) hmem hend (by convert hsf using 1 <;> omega)
      rw [show j+(t+1) = (j+t)+1 by omega, terms_succ, hn]
      constructor
      · intro m
        rw [List.mem_append, hmem]
        simp only [List.mem_singleton]
        omega
      · simp
  intro t ht
  have hh := (aux t (by omega)).2
  rw [show j+1+t = (j+t)+1 by omega, a_eq_last, hh]



/-- The arithmetic condition used in the translated-envelope argument.
    The first clause gives an exact local squarefree pattern; the second
    bounds all lists of distinct bad odd sums in the far-envelope windows. -/
def GoodCenter (k : ℕ) : Prop :=
  2000000 ≤ k ∧
  (∀ s : ℤ, s % 2 = 1 → s.natAbs ≤ 1500000 →
    (Squarefree ((2 * (k : ℤ) + s).toNat) ↔ Squarefree s.natAbs)) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ k →
    let e := 20000 + (k - n) / 20
    ∀ (lo hi : ℤ) (xs : List ℕ), xs.Nodup →
      (∀ x ∈ xs, lo ≤ (x : ℤ) ∧ (x : ℤ) ≤ hi ∧ x % 2 = 1 ∧ ¬Squarefree x) →
      10 * (hi-lo) ≤ 43 * (e : ℤ) →
      2 * (k : ℤ) - 45 * (e : ℤ) ≤ lo →
      hi ≤ 2 * (k : ℤ) + 45 * (e : ℤ) →
      xs.length ≤ e / 2)

def H1 : Prop := ∀ N : ℕ, ∃ k > N, GoodCenter k

def H2 : Prop := ∀ k, GoodCenter k →
    (∀ m, m ∈ terms (k-806) ↔ 1 ≤ m ∧ m ≤ k-805) ∧
    (terms (k-806)).getLast! = k-805

lemma seven_squarefree (k : ℕ) (hk : GoodCenter k) :
    ∀ t < 7, Squarefree (2*(k-805+t)+1) := by
  intro t ht
  let s : ℤ := -1609 + 2 * (t : ℤ)
  have hodd : s % 2 = 1 := by dsimp [s]; omega
  have habs : s.natAbs ≤ 1500000 := by
    dsimp [s]
    omega
  have hs : Squarefree s.natAbs := by
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change Squarefree 1609; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1607; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1605; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1603; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1601; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1599; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
    · change Squarefree 1597; rw [Nat.squarefree_iff_minSqFac]; decide +kernel
  have h := (hk.2.1 s hodd habs).mpr hs
  have he : (2 * (k : ℤ) + s).toNat = 2*(k-805+t)+1 := by
    have hkl := hk.1
    dsimp [s]
    omega
  rwa [he] at h

set_option maxRecDepth 4000 in
/-- Verified implication from the arithmetic-center and synchronization
    subproblems to the exact infinite-streak conjecture. -/
theorem reduced_main (h1 : H1) (h2 : H2) : Goal := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hkN,hk⟩ := h1 (N+805)
  obtain ⟨hmem,hlast⟩ := h2 k hk
  have hkl := hk.1
  let j := k-806
  have hji : j+1 = k-805 := by dsimp [j]; omega
  have hmem' : ∀ m, m ∈ terms j ↔ 1 ≤ m ∧ m ≤ j+1 := by
    intro m
    have hh := hmem m
    exact hh.trans (by rw [hji])
  have hlast' : (terms j).getLast! = j+1 := by
    exact hlast.trans hji.symm
  have hs : ∀ t < 7, Squarefree (2*(j+1+t)+1) := by
    rw [hji]
    exact seven_squarefree k hk
  have hst := clean_streak j hmem' hlast' hs
  have ha : a (j+1) = j+1 := by simpa using hst 0 (by decide)
  refine ⟨j+1, ?_, by dsimp [j]; omega⟩
  change 1 ≤ j+1 ∧ ∀ t < 8, a ((j+1)+t) = a (j+1)+t
  refine ⟨by omega, ?_⟩
  intro t ht
  rw [ha]
  exact hst t ht



lemma a_one : a 1 = 1 := by rfl

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases h : n = 1
  · subst n; rw [a_one]
  · obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
    rw [a_succ_succ]
    exact (next_mem j).1

lemma a_parity {n : ℕ} (hn : 1 ≤ n) : a n % 2 = n % 2 := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  rw [a_eq_last, parity_last]

lemma terms_mem_iff (j m : ℕ) :
    m ∈ terms j ↔ ∃ n, 1 ≤ n ∧ n ≤ j+1 ∧ a n = m := by
  induction j with
  | zero =>
    constructor
    · intro h
      refine ⟨1, by omega, by omega, ?_⟩
      have hm : m = 1 := by simpa [terms] using h
      simpa [a_one] using hm.symm
    · rintro ⟨n,hn,hn',hm⟩
      have he : n = 1 := by omega
      subst n
      rw [a_one] at hm
      simp [terms, ← hm]
  | succ j ih =>
    rw [terms_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨n,hn,hj,hm⟩ | hm)
      · exact ⟨n,hn,by omega,hm⟩
      · exact ⟨j+2,by omega,by omega,by rw [a_succ_succ,hm]⟩
    · rintro ⟨n,hn,hj,hm⟩
      by_cases h : n ≤ j+1
      · exact Or.inl ⟨n,hn,h,hm⟩
      · have he : n = j+2 := by omega
        rw [he,a_succ_succ] at hm
        exact Or.inr hm.symm

lemma a_inj_of_lt {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) : a i ≠ a n := by
  intro h
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
  have hm : a i ∈ terms j :=
    (terms_mem_iff j (a i)).mpr ⟨i,hi,by omega,rfl⟩
  rw [h,a_succ_succ] at hm
  exact (next_mem j).2.1 hm

lemma greedy_rejection {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hp : m%2 = n%2) (hunused : ∀ i, 1 ≤ i → i < n → a i ≠ m)
    (hlt : m < a n) : ¬ Squarefree (a (n-1)+m) := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
  intro hs
  have hc : m ∈ Candidates j := by
    refine ⟨hm, ?_, by omega, ?_⟩
    · intro hmem
      obtain ⟨i,hi,hij,he⟩ := (terms_mem_iff j m).mp hmem
      exact hunused i hi (by omega) he
    · rw [show j+2-1 = j+1 by omega, a_eq_last] at hs
      exact hs
  have hle := next_le j m hc
  rw [a_succ_succ] at hlt
  omega


end A077223

namespace A077223
open Finset

def paritySet (N p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => m%2 = p%2)

lemma mem_paritySet {N p m : ℕ} : m ∈ paritySet N p ↔
    1 ≤ m ∧ m ≤ N ∧ m%2 = p%2 := by
  simp [paritySet, and_assoc]

lemma card_paritySet (N p : ℕ) : (paritySet N p).card = (N + p%2)/2 := by
  let f := fun i : ℕ => 2 - p%2 + 2*i
  have hf : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  have he : paritySet N p = (Finset.range ((N+p%2)/2)).image f := by
    ext m
    rw [mem_paritySet, Finset.mem_image]
    constructor
    · rintro ⟨hm,hN,hp⟩
      refine ⟨(m-(2-p%2))/2, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [f]
      omega
    · rintro ⟨i,hi,rfl⟩
      have hb := Finset.mem_range.mp hi
      dsimp [f]
      omega
  rw [he, Finset.card_image_of_injective _ hf, Finset.card_range]


lemma overshoot_witness (n d : ℕ) (hn : 2 ≤ n) (hgt : n+d < a n) :
    ∃ xs : List ℕ, xs.Nodup ∧ d/2+1 ≤ xs.length ∧
      ∀ z ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n+d ∧ m%2 = n%2 ∧
        (∀ i, 1 ≤ i → i < n → a i ≠ m) ∧
        z = a (n-1)+m ∧ z%2 = 1 ∧ ¬Squarefree z := by
  classical
  let P := paritySet (n+d) n
  let B := (paritySet (n-1) n).image a
  let M := P \ B
  let S := M.image (fun m => a (n-1)+m)
  have hB : B.card ≤ ((n-1)+n%2)/2 := by
    dsimp [B]
    exact Finset.card_image_le.trans_eq (card_paritySet _ _)
  have hP : P.card = (n+d+n%2)/2 := card_paritySet _ _
  have hM : P.card ≤ M.card+B.card := Finset.card_le_card_sdiff_add_card
  have hS : S.card = M.card := by
    dsimp [S]
    apply Finset.card_image_of_injective
    intro m m' h
    change a (n-1)+m = a (n-1)+m' at h
    omega
  refine ⟨S.toList,S.nodup_toList,?_,?_⟩
  · rw [Finset.length_toList,hS]
    omega
  · intro z hz
    rw [Finset.mem_toList] at hz
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hmP,hmB⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hm1,hmnd,hmpar⟩ := mem_paritySet.mp hmP
    have hu : ∀ i, 1 ≤ i → i < n → a i ≠ m := by
      intro i hi hin he
      apply hmB
      apply Finset.mem_image.mpr
      refine ⟨i,mem_paritySet.mpr ⟨hi,by omega,?_⟩,he⟩
      have hp := a_parity hi
      omega
    have hpar := a_parity (n:=n-1) (by omega)
    refine ⟨m,hm1,hmnd,hmpar,hu,rfl,by omega,?_⟩
    exact greedy_rejection hn hm1 hmpar hu (by omega)

lemma lag_witness (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hmissing : ∀ i, 1 ≤ i → i ≤ n → a i ≠ m) :
    ∃ xs : List ℕ, xs.Nodup ∧ (n-m)/2+1 ≤ xs.length ∧
      ∀ z ∈ xs, ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ j%2 = m%2 ∧
        m < a j ∧ z = a (j-1)+m ∧ z%2 = 1 ∧ ¬Squarefree z := by
  classical
  let T := paritySet n m
  let P := T.image a
  let B := (paritySet m m).erase m
  let J := T.filter (fun j => m < a j)
  let S := J.image (fun j => a (j-1)+m)
  have hP : P.card = (n+m%2)/2 := by
    dsimp [P]
    rw [Finset.card_image_of_injOn,card_paritySet]
    intro i hi j hj h
    have hi1 := (mem_paritySet.mp hi).1
    have hj1 := (mem_paritySet.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact a_inj_of_lt hi1 hlt h
    · exact a_inj_of_lt hj1 hlt h.symm
  have hB : B.card = (m+m%2)/2-1 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (mem_paritySet.mpr ⟨hm,le_rfl,rfl⟩),card_paritySet]
  have hJsub : P \ B ⊆ J.image a := by
    intro y hy
    obtain ⟨hyP,hyB⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hyP
    obtain ⟨hj1,hjn,hjpar⟩ := mem_paritySet.mp hj
    have hjgt : m < a j := by
      by_contra! hle
      have hpar := a_parity hj1
      have hapos := a_pos hj1
      apply hyB
      exact Finset.mem_erase.mpr ⟨hmissing j hj1 hjn, mem_paritySet.mpr ⟨hapos,hle,by omega⟩⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hjgt⟩,rfl⟩
  have hle : (P \ B).card ≤ J.card :=
    (Finset.card_le_card hJsub).trans Finset.card_image_le
  have hB' : 1 ≤ (m+m%2)/2 := by omega
  have hcard : P.card ≤ (P \ B).card+B.card := Finset.card_le_card_sdiff_add_card
  have hJ2 : ∀ j ∈ J, 2 ≤ j := by
    intro j hj
    obtain ⟨hT,hgt⟩ := Finset.mem_filter.mp hj
    have hj1 := (mem_paritySet.mp hT).1
    by_contra! hlt
    have he : j = 1 := by omega
    rw [he,a_one] at hgt
    omega
  have hS : S.card = J.card := by
    dsimp [S]
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hi2 := hJ2 i hi
    have hj2 := hJ2 j hj
    change a (i-1)+m = a (j-1)+m at he
    have he' : a (i-1) = a (j-1) := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact a_inj_of_lt (i:=i-1) (n:=j-1) (by omega) (by omega) he'
    · exact a_inj_of_lt (i:=j-1) (n:=i-1) (by omega) (by omega) he'.symm
  refine ⟨S.toList,S.nodup_toList,?_,?_⟩
  · rw [Finset.length_toList,hS]
    omega
  · intro z hz
    rw [Finset.mem_toList] at hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj2 := hJ2 j hj
    obtain ⟨hjT,hgt⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1,hjn,hjpar⟩ := mem_paritySet.mp hjT
    have hpar := a_parity (n:=j-1) (by omega)
    refine ⟨j,hj2,hjn,hjpar,hgt,rfl,by omega,?_⟩
    exact greedy_rejection hj2 hm hjpar.symm (fun i hi hij => hmissing i hi (by omega)) hgt


end A077223

namespace A077223

def E (k n : ℕ) : ℕ := 20000 + (k-n)/20

def EnvelopeAt (k n : ℕ) : Prop :=
  (1 ≤ n → a n ≤ n+E k n) ∧
  ∀ m, 1 ≤ m → (∀ i, 1 ≤ i → i ≤ n → a i ≠ m) → n ≤ m+E k n

lemma E_lower (k n : ℕ) : 20000 ≤ E k n := by simp [E]

lemma E_rel {k j n : ℕ} (hj : j ≤ n) (hn : n ≤ k) :
    E k j ≤ E k n + (n-j)/20+1 := by
  dsimp [E]
  omega

lemma E_dist {k n : ℕ} (hn : n ≤ k) : k-n < 20*E k n := by
  dsimp [E]
  omega

set_option maxHeartbeats 1000000 in
theorem far_envelope (k : ℕ) (hk : GoodCenter k) : ∀ n ≤ k, EnvelopeAt k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnk
    have e0 := E_lower k n
    have ed := E_dist hnk
    by_cases hn : n < 2
    · constructor
      · intro h1
        have he : n = 1 := by omega
        rw [he,a_one]
        omega
      · intro m hm _
        omega
    have hn2 : 2 ≤ n := by omega
    have prev := ih (n-1) (by omega) (by omega)
    have prev2 := ih (n-2) (by omega) (by omega)
    have e1 := E_rel (k:=k) (j:=n-1) (n:=n) (by omega) hnk
    have e2 := E_rel (k:=k) (j:=n-2) (n:=n) (by omega) hnk
    have hxupper := prev.1 (by omega)
    have hxlower : n-2 ≤ a (n-1)+E k (n-2) := by
      apply prev2.2 _ (a_pos (by omega))
      intro i hi hin
      exact a_inj_of_lt hi (by omega)
    have U : a n ≤ n + E k n := by
      by_contra! hgt
      obtain ⟨xs,hd,hlen,hxs⟩ := overshoot_witness n (E k n) hn2 hgt
      let lo : ℤ := 2*(n:ℤ)-2*(E k n:ℤ)-5
      let hi : ℤ := 2*(n:ℤ)+2*(E k n:ℤ)
      have hmem : ∀ z ∈ xs, lo ≤ (z:ℤ) ∧ (z:ℤ) ≤ hi ∧ z%2 = 1 ∧ ¬Squarefree z := by
        intro z hz
        obtain ⟨m,hm,hmd,_,hu,rfl,hpar,hbad⟩ := hxs z hz
        have hmlo := prev.2 m hm (fun i hi hin => hu i hi (by omega))
        refine ⟨?_,?_,hpar,hbad⟩ <;> dsimp [lo,hi] <;> omega
      have hwidth : 10*(hi-lo) ≤ 43*(E k n:ℤ) := by dsimp [lo,hi]; omega
      have hlo : 2*(k:ℤ)-45*(E k n:ℤ) ≤ lo := by dsimp [lo]; omega
      have hhi : hi ≤ 2*(k:ℤ)+45*(E k n:ℤ) := by dsimp [hi]; omega
      have hc := hk.2.2 n (by omega) hnk lo hi xs hd hmem hwidth hlo hhi
      change xs.length ≤ (E k n)/2 at hc
      omega
    refine ⟨fun _ => U,?_⟩
    intro m hm hmissing
    by_contra! hlag
    have mlo := prev.2 m hm (fun i hi hin => hmissing i hi (by omega))
    obtain ⟨xs,hd,hlen,hxs⟩ := lag_witness n m hm (by omega) hmissing
    let lo : ℤ := 2*(n:ℤ)-((43*(E k n))/10 : ℕ)
    let hi : ℤ := 2*(n:ℤ)-1
    have hmem : ∀ z ∈ xs, lo ≤ (z:ℤ) ∧ (z:ℤ) ≤ hi ∧ z%2 = 1 ∧ ¬Squarefree z := by
      intro z hz
      obtain ⟨j,hj2,hjn,_,hjgt,rfl,hpar,hbad⟩ := hxs z hz
      have Uj : a j ≤ j+E k j := by
        by_cases he : j = n
        · rw [he]; exact U
        · exact (ih j (by omega) (by omega)).1 (by omega)
      have ej := E_rel (k:=k) (j:=j) (n:=n) hjn hnk
      have ej1 := E_rel (k:=k) (j:=j-1) (n:=n) (by omega) hnk
      have ej2 := E_rel (k:=k) (j:=j-2) (n:=n) (by omega) hnk
      have xpup := (ih (j-1) (by omega) (by omega)).1 (by omega)
      have xplo : j-2 ≤ a (j-1)+E k (j-2) := by
        apply (ih (j-2) (by omega) (by omega)).2 _ (a_pos (by omega))
        intro i hi hin
        exact a_inj_of_lt hi (by omega)
      refine ⟨?_,?_,hpar,hbad⟩
      · dsimp [lo]
        omega
      · dsimp [hi]
        omega
    have hwidth : 10*(hi-lo) ≤ 43*(E k n:ℤ) := by dsimp [lo,hi]; omega
    have hlo : 2*(k:ℤ)-45*(E k n:ℤ) ≤ lo := by dsimp [lo]; omega
    have hhi : hi ≤ 2*(k:ℤ)+45*(E k n:ℤ) := by dsimp [hi]; omega
    have hc := hk.2.2 n (by omega) hnk lo hi xs hd hmem hwidth hlo hhi
    change xs.length ≤ (E k n)/2 at hc
    omega


end A077223

namespace A077223

def BoundAt (U L : ℕ→ℕ) (n : ℕ) : Prop :=
  (1 ≤ n → a n ≤ n+U n) ∧
  ∀ m, 1 ≤ m → (∀ i, 1 ≤ i → i ≤ n → a i ≠ m) → n ≤ m+L n

/-- A purely arithmetic certificate of the upper and lag bounds at one step.
It contains no reference to the sequence a. -/
def ValidAt (U L : ℕ→ℕ) (n : ℕ) : Prop :=
  (∀ x : ℕ, 1 ≤ x → x%2 = (n-1)%2 → n-2 ≤ x+L (n-2) →
    x ≤ n-1+U (n-1) →
    ∀ xs : List ℕ, xs.Nodup →
      (∀ z ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n+U n ∧ n-1 ≤ m+L (n-1) ∧
        z = x+m ∧ z%2 = 1 ∧ ¬Squarefree z) →
      xs.length ≤ U n/2) ∧
  (∀ m : ℕ, 1 ≤ m → n-1 ≤ m+L (n-1) → m+L n < n →
    ∀ xs : List ℕ, xs.Nodup →
      (∀ z ∈ xs, ∃ j x : ℕ, 2 ≤ j ∧ j ≤ n ∧ j%2 = m%2 ∧
        m < j+U j ∧ j-2 ≤ x+L (j-2) ∧ x ≤ j-1+U (j-1) ∧
        z = x+m ∧ z%2 = 1 ∧ ¬Squarefree z) →
      xs.length ≤ (n-m)/2)

set_option maxHeartbeats 1000000 in
theorem valid_step (U L : ℕ→ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hprev : ∀ j < n, BoundAt U L j) (hvalid : ValidAt U L n) :
    BoundAt U L n := by
  have hxup := (hprev (n-1) (by omega)).1 (by omega)
  have hxlo : n-2 ≤ a (n-1)+L (n-2) := by
    apply (hprev (n-2) (by omega)).2 _ (a_pos (by omega))
    intro i hi hin
    exact a_inj_of_lt hi (by omega)
  have Ubound : a n ≤ n+U n := by
    by_contra! hgt
    obtain ⟨xs,hd,hl,hxs⟩ := overshoot_witness n (U n) hn hgt
    have hcard := hvalid.1 (a (n-1)) (a_pos (by omega)) (a_parity (by omega)) hxlo hxup xs hd
    have hmem : ∀ z ∈ xs, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n+U n ∧ n-1 ≤ m+L (n-1) ∧
        z = a (n-1)+m ∧ z%2 = 1 ∧ ¬Squarefree z := by
      intro z hz
      obtain ⟨m,hm,hup,_,hu,he,hpar,hbad⟩ := hxs z hz
      refine ⟨m,hm,hup,?_,he,hpar,hbad⟩
      exact (hprev (n-1) (by omega)).2 m hm (fun i hi hin => hu i hi (by omega))
    have hc := hcard hmem
    omega
  refine ⟨fun _ => Ubound,?_⟩
  intro m hm hmissing
  by_contra! hlag
  have hmlo := (hprev (n-1) (by omega)).2 m hm (fun i hi hin => hmissing i hi (by omega))
  obtain ⟨xs,hd,hl,hxs⟩ := lag_witness n m hm (by omega) hmissing
  have hcard := hvalid.2 m hm hmlo hlag xs hd
  have hmem : ∀ z ∈ xs, ∃ j x : ℕ, 2 ≤ j ∧ j ≤ n ∧ j%2 = m%2 ∧
        m < j+U j ∧ j-2 ≤ x+L (j-2) ∧ x ≤ j-1+U (j-1) ∧
        z = x+m ∧ z%2 = 1 ∧ ¬Squarefree z := by
    intro z hz
    obtain ⟨j,hj2,hjn,hjp,hgt,he,hpar,hbad⟩ := hxs z hz
    have hjup : a j ≤ j+U j := by
      by_cases he : j = n
      · rw [he]; exact Ubound
      · exact (hprev j (by omega)).1 (by omega)
    have hxlo : j-2 ≤ a (j-1)+L (j-2) := by
      apply (hprev (j-2) (by omega)).2 _ (a_pos (by omega))
      intro i hi hin
      exact a_inj_of_lt hi (by omega)
    have hxup := (hprev (j-1) (by omega)).1 (by omega)
    exact ⟨j,a (j-1),hj2,hjn,hjp,by omega,hxlo,hxup,he,hpar,hbad⟩
  have hc := hcard hmem
  omega

theorem certificate_sound (k K : ℕ) (hk : GoodCenter k) (hK : K ≤ k)
    (U L : ℕ→ℕ)
    (hbase : ∀ n < k-600000, E k n ≤ U n ∧ E k n ≤ L n)
    (hcert : ∀ n, k-600000 ≤ n → n ≤ K → ValidAt U L n) :
    ∀ n ≤ K, BoundAt U L n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnK
    by_cases hb : n < k-600000
    · have hh := far_envelope k hk n (by omega)
      have hb' := hbase n hb
      refine ⟨fun hn => ?_,fun m hm hmissing => ?_⟩
      · have hh' := hh.1 hn
        omega
      · have hh' := hh.2 m hm hmissing
        omega
    · have hklo := hk.1
      apply valid_step U L n (by omega)
      · intro j hj
        exact ih j hj (by omega)
      · exact hcert n (by omega) hnK



lemma prefixValues_eq {n : ℕ} (hub : ∀ i, 1 ≤ i → i ≤ n → a i ≤ n) :
    (Finset.Icc 1 n).image a = Finset.Icc 1 n := by
  have hsub : (Finset.Icc 1 n).image a ⊆ Finset.Icc 1 n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨a_pos hi1,hub i hi1 hin⟩
  have hcard : ((Finset.Icc 1 n).image a).card = (Finset.Icc 1 n).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hj1 := (Finset.mem_Icc.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact a_inj_of_lt hi1 hlt he
    · exact a_inj_of_lt hj1 hlt he.symm
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

lemma clean_from_upper (n : ℕ) (hn : 1 ≤ n)
    (hU : a n ≤ n) (hprev : ∀ i, 1 ≤ i → i < n → a i ≤ n-1) :
    (∀ m, m ∈ terms (n-1) ↔ 1 ≤ m ∧ m ≤ n) ∧
    (terms (n-1)).getLast! = n := by
  have hp := prefixValues_eq (n:=n-1) (fun i hi hin => hprev i hi (by omega))
  have hcur : a n = n := by
    by_contra hne
    have hle : a n ≤ n-1 := by omega
    have hm : a n ∈ Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨a_pos hn,hle⟩
    rw [← hp] at hm
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
    exact a_inj_of_lt hi1 (by omega) he
  have hfull := prefixValues_eq (n:=n) (fun i hi hin => by
    by_cases he : i = n
    · rwa [he]
    · have hh := hprev i hi (by omega); omega)
  constructor
  · intro m
    rw [terms_mem_iff]
    constructor
    · rintro ⟨i,hi,hin,he⟩
      have hii : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi,by omega⟩
      have hm : m ∈ (Finset.Icc 1 n).image a := Finset.mem_image.mpr ⟨i,hii,he⟩
      rw [hfull] at hm
      exact Finset.mem_Icc.mp hm
    · intro hm
      have hm' : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hm
      rw [← hfull] at hm'
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm'
      obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
      exact ⟨i,hi1,by omega,he⟩
  · have he := a_eq_last (n-1)
    rw [show n-1+1 = n by omega,hcur] at he
    exact he.symm

theorem certificate_reset (k K : ℕ) (hk : GoodCenter k) (hK : 1 ≤ K) (hKk : K ≤ k)
    (U L : ℕ→ℕ)
    (hbase : ∀ n < k-600000, E k n≤ U n ∧ E k n≤ L n)
    (hcert : ∀ n, k-600000 ≤ n → n ≤ K → ValidAt U L n)
    (hUK : U K = 0)
    (hUprev : ∀ n, 1 ≤ n → n < K → n+U n ≤ K-1) :
    (∀ m, m ∈ terms (K-1) ↔ 1 ≤ m ∧ m ≤ K) ∧
    (terms (K-1)).getLast! = K := by
  have h := certificate_sound k K hk hKk U L hbase hcert
  apply clean_from_upper K hK
  · have h' := (h K le_rfl).1 hK
    omega
  · intro n hn hnK
    exact ((h n (by omega)).1 hn).trans (hUprev n hn hnK)


end A077223

namespace A077223

def trace : List ℕ := [0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]

def traceGood (j : ℕ) : Prop :=
  let x := trace.getD j 0
  let y := trace.getD (j+1) 0
  1 ≤ y ∧ y ≤ 11 ∧ y%2 = (j+1)%2 ∧ y ∉ trace.take (j+1) ∧
    ((-1276 : ℤ)+(x:ℤ)+(y:ℤ)).natAbs.minSqFac = none ∧
    (∀ m : Fin y, 1 ≤ m.val → m.val%2 = (j+1)%2 →
      m.val ∈ trace.take (j+1) ∨
      ((-1276 : ℤ)+(x:ℤ)+(m.val:ℤ)).natAbs.minSqFac ≠ none)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma trace_good : ∀ j : Fin 11, traceGood j.val := by
  unfold traceGood
  decide +kernel

lemma trace_length : trace.length = 12 := by decide +kernel

lemma trace_bound (i : ℕ) (hi : i ≤ 11) : trace.getD i 0 ≤ 11 := by
  have h : ∀ j : Fin 12, trace.getD j.val 0 ≤ 11 := by decide +kernel
  exact h ⟨i,by omega⟩

lemma trace_final (i : ℕ) (hi : i < 8) : trace.getD (4+i) 0 = 4+i := by
  have h : ∀ j : Fin 8, trace.getD (4+j.val) 0 = 4+j.val := by decide +kernel
  exact h ⟨i,hi⟩



lemma trace_mem_take (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 11) :
    trace.getD i 0 ∈ trace.take (j+1) := by
  have hlen : i < (trace.take (j+1)).length := by rw [List.length_take,trace_length]; omega
  have hilen : i < trace.length := by rw [trace_length]; omega
  apply List.mem_iff_getElem.mpr
  refine ⟨i,hlen,?_⟩
  rw [List.getElem_take, List.getD_eq_getElem trace 0 hilen]

lemma trace_mem_take_inv (m j : ℕ) (hm : m ∈ trace.take (j+1)) :
    ∃ i ≤ j, trace.getD i 0 = m := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  have hil := List.length_take_le' (j+1) trace
  have hij := List.length_take_le (j+1) trace
  have hilen : i < trace.length := by omega
  refine ⟨i,by omega,?_⟩
  rw [List.getElem_take] at he
  rwa [List.getD_eq_getElem trace 0 hilen]

lemma shift_sf (k x y : ℕ) (hk : GoodCenter k)
    (hx : x ≤ 11) (hy : y ≤ 11) (hodd : (x+y)%2 = 1) :
    Squarefree ((k-638+x)+(k-638+y)) ↔
      ((-1276 : ℤ)+(x:ℤ)+(y:ℤ)).natAbs.minSqFac = none := by
  let s : ℤ := -1276 + (x:ℤ)+(y:ℤ)
  have hsodd : s%2 = 1 := by dsimp [s]; omega
  have hsabs : s.natAbs ≤ 1500000 := by dsimp [s]; omega
  have he : (2*(k:ℤ)+s).toNat = (k-638+x)+(k-638+y) := by
    have hk' := hk.1
    dsimp [s]
    omega
  have hh := hk.2.1 s hsodd hsabs
  rw [he] at hh
  exact hh.trans Nat.squarefree_iff_minSqFac

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem trace_sound (k : ℕ) (hk : GoodCenter k)
    (hclean : ∀ m, m ∈ terms (k-639) ↔ 1 ≤ m ∧ m ≤ k-638)
    (hlast : (terms (k-639)).getLast! = k-638) :
    ∀ j ≤ 11, a (k-638+j) = k-638+trace.getD j 0 := by
  let K := k-638
  have hklo := hk.1
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hK' : K-1 = k-639 := by dsimp [K]; omega
  have hcl : ∀ m, m ∈ terms (K-1) ↔ 1 ≤ m ∧ m ≤ K := by
    intro m
    rw [hK']
    exact hclean m
  have hlast' : (terms (K-1)).getLast! = K := by
    rw [hK']; exact hlast
  have h0 : trace.getD 0 0 = 0 := by decide +kernel
  have haK : a K = K := by
    have hh := a_eq_last (K-1)
    rw [show K-1+1 = K by omega,hlast'] at hh
    exact hh
  -- All earlier positive values up to the reset have been used.
  have hbmem : ∀ m, 1 ≤ m → m ≤ K → ∃ i, 1 ≤ i ∧ i ≤ K ∧ a i = m := by
    intro m hm hmk
    have hh := (terms_mem_iff (K-1) m).mp ((hcl m).mpr ⟨hm,hmk⟩)
    obtain ⟨i,hi,hiK,he⟩ := hh
    exact ⟨i,hi,by omega,he⟩
  have hble : ∀ i, 1 ≤ i → i ≤ K → a i ≤ K := by
    intro i hi hik
    have hm : a i ∈ terms (K-1) :=
      (terms_mem_iff (K-1) (a i)).mpr ⟨i,hi,by omega,rfl⟩
    exact ((hcl (a i)).mp hm).2
  change ∀ j ≤ 11, a (K+j) = K+trace.getD j 0
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst j
      rw [Nat.add_zero,h0,Nat.add_zero]
      exact haK
    let t := j-1
    have ht : t < 11 := by dsimp [t]; omega
    have htj : t+1 = j := by dsimp [t]; omega
    have htrace := trace_good ⟨t,ht⟩
    let x := trace.getD t 0
    let y := trace.getD (t+1) 0
    change 1 ≤ y ∧ y ≤ 11 ∧ y%2 = (t+1)%2 ∧ y ∉ trace.take (t+1) ∧
      ((-1276 : ℤ)+(x:ℤ)+(y:ℤ)).natAbs.minSqFac = none ∧
      (∀ m : Fin y, 1 ≤ m.val → m.val%2 = (t+1)%2 →
      m.val ∈ trace.take (t+1) ∨ ((-1276 : ℤ)+(x:ℤ)+(m.val:ℤ)).natAbs.minSqFac ≠ none) at htrace
    obtain ⟨hy,hyup,hypar,hynot,hysf,hymin⟩ := htrace
    have hxup : x ≤ 11 := trace_bound t (by omega)
    have hax : a (K+t) = K+x := ih t (by omega) (by omega)
    have hxpar : x%2 = t%2 := by
      have hpa := a_parity (n:=K+t) (by omega)
      rw [hax] at hpa
      omega
    let l := K+t-1
    have hl : l+1 = K+t := by dsimp [l]; omega
    have hl2 : l+2 = K+j := by dsimp [l]; omega
    have hlastl : (terms l).getLast! = K+x := by
      rw [← a_eq_last,hl,hax]
    -- A prefix-offset occurs exactly if it appears in the trace.
    have hprefix : ∀ m, 1 ≤ m → m > K →
        (m ∈ terms l ↔ m-K ∈ trace.take (t+1)) := by
      intro m hm hmK
      constructor
      · intro hmem
        obtain ⟨i,hi,hil,he⟩ := (terms_mem_iff l m).mp hmem
        have hiK : K < i := by
          by_contra! hle
          have hh := hble i hi hle
          omega
        have hit : i-K ≤ t := by omega
        have hii := ih (i-K) (by omega) (by omega)
        have hindex : K+(i-K) = i := by omega
        rw [hindex,he] at hii
        have he2 : m-K = trace.getD (i-K) 0 := by omega
        rw [he2]
        exact trace_mem_take (i-K) t hit (by omega)
      · intro hmem
        obtain ⟨i,hit,he⟩ := trace_mem_take_inv (m-K) t hmem
        have hii := ih i (by omega) (by omega)
        have hval : a (K+i) = m := by rw [hii,he]; omega
        exact (terms_mem_iff l m).mpr ⟨K+i,by omega,by omega,hval⟩
    have hc : K+y ∈ Candidates l := by
      refine ⟨by omega,?_,by omega,?_⟩
      · intro hm
        have hh := (hprefix (K+y) (by omega) (by omega)).mp hm
        have he : K+y-K = y := by omega
        rw [he] at hh
        exact hynot hh
      · rw [hlastl]
        exact (shift_sf k x y hk hxup hyup (by omega)).mpr hysf
    have hle := next_le l (K+y) hc
    have hge : K+y ≤ next l := by
      by_contra! hgt
      have hm := next_mem l
      have hmpos := hm.1
      have hmnot := hm.2.1
      have hmpar := hm.2.2.1
      have hmsf := hm.2.2.2
      have hmK : K < next l := by
        by_contra! hKle
        obtain ⟨i,hi,hik,he⟩ := hbmem (next l) hmpos hKle
        exact hmnot ((terms_mem_iff l (next l)).mpr ⟨i,hi,by omega,he⟩)
      let u := next l-K
      have hu : 1 ≤ u := by dsimp [u]; omega
      have huy : u < y := by dsimp [u]; omega
      have hupar : u%2 = (t+1)%2 := by dsimp [u,l] at *; omega
      have hc' := hymin ⟨u,huy⟩ hu hupar
      rcases hc' with hmem|hbad
      · exact hmnot ((hprefix (next l) hmpos hmK).mpr hmem)
      · have hsum : next l = K+u := by dsimp [u]; omega
        rw [hlastl,hsum] at hmsf
        exact hbad ((shift_sf k x u hk hxup (by omega) (by omega)).mp hmsf)
    have he : next l = K+y := by omega
    rw [← hl2,a_succ_succ,he]
    change K+trace.getD (t+1) 0 = K+trace.getD j 0
    rw [htj]


end A077223

namespace A077223

set_option maxHeartbeats 1000000 in
/-- Discrete centered maximal inequality at threshold 1/20000.
Greedily remove the largest witness interval and the centers within
twice its radius. No measure theory or asymptotic assumption. -/
theorem covering_count (r : ℕ→ℕ) (C B : Finset ℕ)
    (hr : ∀ z ∈ C, 1 ≤ r z)
    (hbad : ∀ z ∈ C, r z < 20000*(B ∩ Finset.Icc (z-r z) (z+r z)).card) :
    C.card ≤ 100000*B.card := by
  classical
  induction C using Finset.strongInductionOn generalizing B with
  | _ C ih =>
    by_cases hc : C.Nonempty
    · obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image C r hc
      let R := r z
      let I := Finset.Icc (z-R) (z+R)
      let J := Finset.Icc (z-2*R) (z+2*R)
      let C' := C \ J
      let B' := B \ I
      have hR : 1 ≤ R := hr z hz
      have hzJ : z ∈ J := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have hCprop : C' ⊂ C := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset,?_⟩
        intro he
        have hh : z ∈ C' := by rwa [he]
        exact (Finset.mem_sdiff.mp hh).2 hzJ
      have hR' : ∀ c ∈ C', 1 ≤ r c := fun c hc' => hr c (Finset.mem_sdiff.mp hc').1
      have hbad' : ∀ c ∈ C', r c < 20000*(B' ∩ Finset.Icc (c-r c) (c+r c)).card := by
        intro c hc'
        obtain ⟨hc,hnJ⟩ := Finset.mem_sdiff.mp hc'
        have hrc := hmax c hc
        change r c ≤ R at hrc
        have hsep : c < z-2*R ∨ z+2*R < c := by
          rw [show J = Finset.Icc (z-2*R) (z+2*R) by rfl,Finset.mem_Icc] at hnJ
          omega
        have he : B' ∩ Finset.Icc (c-r c) (c+r c) =
            B ∩ Finset.Icc (c-r c) (c+r c) := by
          ext x
          simp only [Finset.mem_inter,Finset.mem_sdiff,B',Finset.mem_Icc,I]
          constructor
          · rintro ⟨⟨hB,_⟩,hx⟩
            exact ⟨hB,hx⟩
          · rintro ⟨hB,hx⟩
            refine ⟨⟨hB,?_⟩,hx⟩
            intro hxI
            omega
        rw [he]
        exact hbad c hc
      have hrec := ih C' hCprop B' hR' hbad'
      have hCsplit : C'.card + (C ∩ J).card = C.card :=
        Finset.card_sdiff_add_card_inter C J
      have hBsplit : B'.card + (B ∩ I).card = B.card :=
        Finset.card_sdiff_add_card_inter B I
      have hJcard : (C ∩ J).card ≤ J.card := Finset.card_le_card (by exact Finset.inter_subset_right)
      have hJbound : J.card ≤ 5*R := by
        dsimp [J]
        rw [Nat.card_Icc]
        omega
      have hlarge := hbad z hz
      change R < 20000*(B ∩ I).card at hlarge
      omega
    · have he : C=∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      simp [he]


end A077223

namespace A077223

def divisibles (N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => d*d ∣ m)

lemma card_divisibles (N d : ℕ) (hd : 1 ≤ d) :
    (divisibles N d).card = N/(d*d) := by
  have hdd : 0 < d*d := Nat.mul_pos (by omega) (by omega)
  let f := fun t : ℕ => d*d*t
  have hf : Function.Injective f := by
    intro x y he
    change d*d*x = d*d*y at he
    exact Nat.eq_of_mul_eq_mul_left hdd he
  have he : divisibles N d = (Finset.Icc 1 (N/(d*d))).image f := by
    ext m
    simp only [divisibles,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1,hmN⟩,⟨t,ht⟩⟩
      have ht1 : 1 ≤ t := by
        by_contra! hn
        have he : t = 0 := by omega
        rw [he,Nat.mul_zero] at ht
        omega
      have htN : t ≤ N/(d*d) := by
        apply (Nat.le_div_iff_mul_le hdd).mpr
        rw [Nat.mul_comm,← ht]
        exact hmN
      exact ⟨t,⟨ht1,htN⟩,ht.symm⟩
    · rintro ⟨t,⟨ht1,htN⟩,rfl⟩
      have htpos : 0 < t := by omega
      have hm1 : 1 ≤ d*d*t := Nat.mul_pos hdd htpos
      have hmN : d*d*t ≤ N := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hdd).mp htN
      exact ⟨⟨hm1,hmN⟩,⟨t,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ hf,Nat.card_Icc]
  simp

/-- A telescoping integral-free majorant for floor(N/d²). -/
lemma div_sq_bound (N d : ℕ) (hd : 2 ≤ d) :
    N/(d*d) + N/d ≤ N/(d-1) := by
  let q := N/(d*d)
  let r := N/d
  have hdpos : 0 < d := by omega
  have hdd : 0 < d*d := Nat.mul_pos hdpos hdpos
  have hq : q*(d*d) ≤ N := Nat.div_mul_le_self N (d*d)
  have hqr : q*d ≤ r := by
    dsimp [r]
    apply (Nat.le_div_iff_mul_le hdpos).mpr
    rwa [Nat.mul_assoc]
  have hr : r*d ≤ N := Nat.div_mul_le_self N d
  change q+r ≤ N/(d-1)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d-1)).mpr
  have hh : (q+r)*(d-1)+(q+r) = (q+r)*d := by
    rw [← Nat.mul_succ]
    congr
    omega
  have hle : (q+r)*d ≤ N+(q+r) := calc
    (q+r)*d = q*d+r*d := Nat.add_mul q r d
    _ ≤ r+N := Nat.add_le_add hqr hr
    _ ≤ N+(q+r) := by
      rw [Nat.add_comm r N]
      exact Nat.add_le_add_left (Nat.le_add_left r q) N
  rw [← hh] at hle
  exact Nat.le_of_add_le_add_right hle

noncomputable def tailBad (N P Q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => ∃ d ∈ Finset.Icc (P+1) Q, d*d ∣ m)

lemma tailBad_succ (N P Q : ℕ) (hQ : P ≤ Q) :
    tailBad N P (Q+1) = tailBad N P Q ∪ divisibles N (Q+1) := by
  classical
  ext m
  simp only [tailBad,divisibles,Finset.mem_filter,Finset.mem_Icc,Finset.mem_union]
  constructor
  · rintro ⟨hm,⟨d,⟨hd1,hd2⟩,hdiv⟩⟩
    by_cases h : d ≤ Q
    · exact Or.inl ⟨hm,d,⟨hd1,h⟩,hdiv⟩
    · have he : d = Q+1 := by omega
      rw [he] at hdiv
      exact Or.inr ⟨hm,hdiv⟩
  · rintro (⟨hm,d,⟨hd1,hd2⟩,hdiv⟩|⟨hm,hdiv⟩)
    · exact ⟨hm,d,⟨hd1,by omega⟩,hdiv⟩
    · exact ⟨hm,Q+1,⟨by omega,le_rfl⟩,hdiv⟩

/-- Upper bound on the number of positive integers up to N divisible by
any square d² with P < d ≤ Q. It even counts composite d, not just primes. -/
theorem tail_count (N P Q : ℕ) (hP : 1 ≤ P) (hQ : P ≤ Q) :
    (tailBad N P Q).card + N/Q ≤ N/P := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases he : Q = P
    · subst Q
      have hh : tailBad N P P=∅ := by
        classical
        ext m
        simp only [tailBad,Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
        rintro ⟨_,d,⟨hd1,hd2⟩,_⟩
        omega
      simp [hh]
    · have hQP : P ≤ Q-1 := by omega
      have hstep := ih (Q-1) (by omega) hQP
      have hQe : Q-1+1 = Q := by omega
      have heq := tailBad_succ N P (Q-1) hQP
      rw [hQe] at heq
      have hc := Finset.card_union_le (tailBad N P (Q-1)) (divisibles N Q)
      rw [← heq,card_divisibles N Q (by omega)] at hc
      have hd := div_sq_bound N Q (by omega)
      omega


end A077223

namespace A077223

theorem local_cover_count (H : ℕ) (C B : Finset ℕ)
    (h : ∀ c ∈ C, ∃ b ∈ B, b-H ≤ c ∧ c ≤ b+H) :
    C.card ≤ (2*H+1)*B.card := by
  classical
  induction B using Finset.induction_on generalizing C with
  | empty =>
    have he : C=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨b,hb,_⟩ := h c hc
      simpa using hb
    simp [he]
  | @insert b B hb ih =>
    let I := Finset.Icc (b-H) (b+H)
    let C' := C \ I
    have h' : ∀ c ∈ C', ∃ z ∈ B, z-H ≤ c ∧ c ≤ z+H := by
      intro c hc
      obtain ⟨hcC,hcI⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨z,hz,hle,hup⟩ := h c hcC
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact False.elim (hcI (Finset.mem_Icc.mpr ⟨hle,hup⟩))
      · exact ⟨z,hz,hle,hup⟩
    have hc := ih C' h'
    have hsplit : C'.card+(C∩I).card = C.card := Finset.card_sdiff_add_card_inter C I
    have hinter : (C∩I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
    have hicard : I.card ≤ 2*H+1 := by
      dsimp [I]
      rw [Nat.card_Icc]
      omega
    rw [Finset.card_insert_of_notMem hb,Nat.mul_succ]
    omega

/-- Large-square exceptional centers: radial violation. The input centers
are the actual integer centers 2k, not the indices k themselves. -/
theorem far_radial_count (N P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ 5*N)
    (C : Finset ℕ) (r : ℕ→ℕ)
    (hr : ∀ c ∈ C, 1 ≤ r c)
    (hbad : ∀ c ∈ C, r c < 20000*
      (tailBad (5*N) P (5*N) ∩ Finset.Icc (c-r c) (c+r c)).card) :
    C.card ≤ 100000*(5*N/P) := by
  have hcover := covering_count r C (tailBad (5*N) P (5*N)) hr hbad
  have hb := tail_count (5*N) P (5*N) hP hPN
  have hb' : (tailBad (5*N) P (5*N)).card ≤ 5*N/P := le_trans (Nat.le_add_right _ _) hb
  exact hcover.trans (Nat.mul_le_mul_left _ hb')

/-- Large-square exceptional centers: a large square in the local window. -/
theorem far_local_count (N P H : ℕ) (hP : 1 ≤ P) (hPN : P ≤ 5*N)
    (C : Finset ℕ)
    (hbad : ∀ c ∈ C, ∃ b ∈ tailBad (5*N) P (5*N), b-H ≤ c ∧ c ≤ b+H) :
    C.card ≤ (2*H+1)*(5*N/P) := by
  have hcover := local_cover_count H C (tailBad (5*N) P (5*N)) hbad
  have hb := tail_count (5*N) P (5*N) hP hPN
  have hb' : (tailBad (5*N) P (5*N)).card ≤ 5*N/P := le_trans (Nat.le_add_right _ _) hb
  exact hcover.trans (Nat.mul_le_mul_left _ hb')


end A077223

namespace A077223

def periodicBad (L : ℕ) (B : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter (fun n=>n%L ∈ B)

/-- Count in an arbitrary interval using the cycle quotient and residue.
If a cycle has at most L/P bad residues, the count times P is at most
the width plus two periods. -/
theorem periodic_interval_bound (L P a b : ℕ) (hL : 0 < L) (hab : a ≤ b)
    (B : Finset ℕ) (hB : B.card*P ≤ L) :
    (periodicBad L B a b).card*P ≤ b-a+2*L := by
  let S := periodicBad L B a b
  let Q := Finset.Icc (a/L) (b/L)
  let f := fun n : ℕ => (n/L,n%L)
  have hf : Set.MapsTo f (S : Set ℕ) (Q.product B : Set (ℕ×ℕ)) := by
    intro n hn
    change n ∈ S at hn
    obtain ⟨hnI,hnB⟩ := Finset.mem_filter.mp hn
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hnI
    change f n ∈ Q.product B
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.div_le_div_right ha,Nat.div_le_div_right hb⟩,hnB⟩
  have hfinj : (S : Set ℕ).InjOn f := by
    intro n _ m _ he
    have h1 : n/L = m/L := congrArg Prod.fst he
    have h2 : n%L = m%L := congrArg Prod.snd he
    calc
      n = n%L+L*(n/L) := (Nat.mod_add_div n L).symm
      _ = m%L+L*(m/L) := by rw [h1,h2]
      _ = m := Nat.mod_add_div m L
  have hc := Finset.card_le_card_of_injOn f hf hfinj
  change S.card ≤ (Q ×ˢ B).card at hc
  rw [Finset.card_product] at hc
  have hQ : Q.card = (b/L+1-a/L) := by dsimp [Q]; rw [Nat.card_Icc]
  have hda : a/L*L ≤ a := Nat.div_mul_le_self a L
  have hdb : b/L*L ≤ b := Nat.div_mul_le_self b L
  have ham : a%L < L := Nat.mod_lt a hL
  have haq : a%L+a/L*L = a := by rw [Nat.mul_comm (a/L) L]; exact Nat.mod_add_div a L
  have hdiv : a/L ≤ b/L := Nat.div_le_div_right hab
  have hQmul : Q.card*L ≤ b-a+2*L := by
    have he : Q.card+a/L = b/L+1 := by rw [hQ]; omega
    have hh := congrArg (fun n=>n*L) he
    change (Q.card+a/L)*L = (b/L+1)*L at hh
    simp only [Nat.add_mul,Nat.one_mul] at hh
    omega
  calc
    S.card*P ≤ (Q.card*B.card)*P := Nat.mul_le_mul_right _ hc
    _ = Q.card*(B.card*P) := Nat.mul_assoc _ _ _
    _ ≤ Q.card*L := Nat.mul_le_mul_left _ hB
    _ ≤ b-a+2*L := hQmul

/-- When the cycle density is <=1/P for P>=80000, a witness of
radial density >1/20000 must have radius smaller than the period. -/
theorem periodic_radius_small (L P c r : ℕ) (hL : 0 < L) (hP : 80000 ≤ P)
    (B : Finset ℕ) (hB : B.card*P ≤ L)
    (hbad : r < 20000*(periodicBad L B (c-r) (c+r)).card) : r < L := by
  by_contra! hr
  have hh := periodic_interval_bound L P (c-r) (c+r) hL (by omega) B hB
  let count := (periodicBad L B (c-r) (c+r)).card
  have hmul : count*80000 ≤ count*P := Nat.mul_le_mul_left _ hP
  change count*P ≤ c+r-(c-r)+2*L at hh
  change r < 20000*count at hbad
  omega


end A077223

namespace A077223

lemma periodic_shift_le (L c d r : ℕ) (hc : r ≤ c) (hd : r ≤ d)
    (hcd : c ≡ d [MOD L]) (B : Finset ℕ) :
    (periodicBad L B (c-r) (c+r)).card ≤ (periodicBad L B (d-r) (d+r)).card := by
  let f := fun m : ℕ => d+m-c
  apply Finset.card_le_card_of_injOn f
  · intro m hm
    change m ∈ periodicBad L B (c-r) (c+r) at hm
    obtain ⟨hmI,hmB⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩ := Finset.mem_Icc.mp hmI
    have he : f m+c = d+m := by dsimp [f]; omega
    have hmod : f m ≡ m [MOD L] := by
      apply hcd.add_right_cancel
      rw [he,Nat.add_comm d m]
    change f m ∈ periodicBad L B (d-r) (d+r)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,?_⟩
    change f m % L ∈ B
    rw [show f m % L = m % L from hmod]
    exact hmB
  · intro m hm n hn he
    change m ∈ periodicBad L B (c-r) (c+r) at hm
    change n ∈ periodicBad L B (c-r) (c+r) at hn
    have hmlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hnlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    dsimp [f] at he
    omega

noncomputable def radResid (L : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter (fun b => ∃ r, 1 ≤ r ∧ r < L ∧
    r < 20000*(periodicBad L B (L+b-r) (L+b+r)).card)

noncomputable def locResid (L H : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range L).filter (fun b => ∃ x, L+b-H ≤ x ∧ x ≤ L+b+H ∧ x%L ∈ B)

lemma radial_residue_mem (L P c r : ℕ) (hL : 0 < L) (hP : 80000 ≤ P)
    (hc : L ≤ c) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B.card*P ≤ L)
    (hbad : r < 20000*(periodicBad L B (c-r) (c+r)).card) :
    c%L ∈ radResid L B := by
  classical
  have hsmall := periodic_radius_small L P c r hL hP B hB hbad
  have hrep : c ≡ L+c%L [MOD L] := by
    change c%L = (L+c%L)%L
    simp [Nat.add_mod,Nat.mod_mod]
  have hle := periodic_shift_le L c (L+c%L) r (by omega) (by omega) hrep B
  unfold radResid
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hL),r,hr,hsmall,by omega⟩

lemma local_residue_mem (L H c x : ℕ) (hL : 0 < L) (hH : H ≤ L)
    (hc : L ≤ c) (B : Finset ℕ) (hx : c-H ≤ x ∧ x ≤ c+H ∧ x%L ∈ B) :
    c%L ∈ locResid L H B := by
  classical
  have hm : c%L < L := Nat.mod_lt _ hL
  let d := L+c%L
  let y := d+x-c
  have he : y+c = d+x := by dsimp [y,d]; omega
  have hcd : c ≡ d [MOD L] := by
    change c%L = (L+c%L)%L
    simp [Nat.add_mod,Nat.mod_mod]
  have hy : y ≡ x [MOD L] := by
    apply hcd.add_right_cancel
    rw [he,Nat.add_comm d x]
  unfold locResid
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hm,y,?_,?_,?_⟩
  · dsimp [y,d]; omega
  · dsimp [y,d]; omega
  · rw [show y%L = x%L from hy]
    exact hx.2.2

lemma periodic_window_inter (L c r : ℕ) (h : c+r ≤ 3*L) (B : Finset ℕ) :
    periodicBad L B (c-r) (c+r) =
     periodicBad L B 0 (3*L) ∩ Finset.Icc (c-r) (c+r) := by
  ext x
  simp only [periodicBad,Finset.mem_filter,Finset.mem_inter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hB⟩
    exact ⟨⟨⟨Nat.zero_le _,by omega⟩,hB⟩,⟨hlo,hhi⟩⟩
  · rintro ⟨⟨_,hB⟩,hlo,hhi⟩
    exact ⟨⟨hlo,hhi⟩,hB⟩

theorem radial_residue_count (L P : ℕ) (hL : 0 < L) (hP : 0 < P)
    (B : Finset ℕ) (hB : B.card*P ≤ L) :
    (radResid L B).card ≤ 100000*(5*L/P) := by
  classical
  let S := radResid L B
  let C := S.image (fun b=>L+b)
  have hC : C.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    change L+x = L+y at h
    omega
  have hx : ∀ c ∈ C, ∃ r, 1 ≤ r ∧ r < L ∧
      r < 20000*(periodicBad L B (c-r) (c+r)).card := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
    change b ∈ radResid L B at hb
    unfold radResid at hb
    exact (Finset.mem_filter.mp hb).2
  let r := fun c : ℕ => if hc : c ∈ C then Classical.choose (hx c hc) else 1
  have hr : ∀ c ∈ C, 1 ≤ r c := by
    intro c hc
    simp only [r,dif_pos hc]
    exact (Classical.choose_spec (hx c hc)).1
  have hbad : ∀ c ∈ C, r c < 20000*
      (periodicBad L B 0 (3*L) ∩ Finset.Icc (c-r c) (c+r c)).card := by
    intro c hc
    have hcr : r c < L := by
      simp only [r,dif_pos hc]
      exact (Classical.choose_spec (hx c hc)).2.1
    have hh : r c < 20000*(periodicBad L B (c-r c) (c+r c)).card := by
      simp only [r,dif_pos hc]
      exact (Classical.choose_spec (hx c hc)).2.2
    obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hc
    change b ∈ radResid L B at hb
    unfold radResid at hb
    have hbL : b < L := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hcr' : c+r c ≤ 3*L := by omega
    rwa [← periodic_window_inter L c (r c) hcr' B]
  have hco := covering_count r C (periodicBad L B 0 (3*L)) hr hbad
  have hw := periodic_interval_bound L P 0 (3*L) hL (by omega) B hB
  have hw' : (periodicBad L B 0 (3*L)).card ≤ 5*L/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    simpa only [Nat.sub_zero] using hw.trans_eq (by omega)
  rw [← hC]
  exact hco.trans (Nat.mul_le_mul_left _ hw')

theorem local_residue_count (L P H : ℕ) (hL : 0 < L) (hP : 0 < P) (hH : H ≤ L)
    (B : Finset ℕ) (hB : B.card*P ≤ L) :
    (locResid L H B).card ≤ (2*H+1)*(5*L/P) := by
  classical
  let S := locResid L H B
  let C := S.image (fun b=>L+b)
  have hC : C.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y h
    change L+x = L+y at h
    omega
  have hx : ∀ c ∈ C, ∃ x ∈ periodicBad L B 0 (3*L), x-H ≤ c ∧ c ≤ x+H := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
    change b ∈ locResid L H B at hb
    unfold locResid at hb
    obtain ⟨hbL,hpro⟩ := Finset.mem_filter.mp hb
    have hbL' := Finset.mem_range.mp hbL
    obtain ⟨x,hlo,hhi,hmod⟩ := hpro
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hmod⟩,by omega,by omega⟩
  have hco := local_cover_count H C (periodicBad L B 0 (3*L)) hx
  have hw := periodic_interval_bound L P 0 (3*L) hL (by omega) B hB
  have hw' : (periodicBad L B 0 (3*L)).card ≤ 5*L/P := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    simpa only [Nat.sub_zero] using hw.trans_eq (by omega)
  rw [← hC]
  exact hco.trans (Nat.mul_le_mul_left _ hw')


end A077223

namespace A077223

/-- A coprime multiplier distributes residue classes bijectively in
each full period. The cardinal inequality is enough for the sieve. -/
theorem progression_count (L T q : ℕ) (hL : 0 < L) (hc : Nat.gcd L q = 1)
    (B : Finset ℕ) :
    ((Finset.range (L*T)).filter (fun j => (q*j)%L ∈ B)).card ≤ T*B.card := by
  let S := (Finset.range (L*T)).filter (fun j => (q*j)%L ∈ B)
  let f := fun j : ℕ => (j/L,(q*j)%L)
  have hf : Set.MapsTo f (S:Set ℕ) (((Finset.range T).product B):Set (ℕ×ℕ)) := by
    intro j hj
    change j ∈ S at hj
    obtain ⟨hjT,hjB⟩ := Finset.mem_filter.mp hj
    have hjT' := Finset.mem_range.mp hjT
    have hq : j/L < T := by
      apply (Nat.div_lt_iff_lt_mul hL).mpr
      rwa [Nat.mul_comm]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq,hjB⟩
  have hinj : (S:Set ℕ).InjOn f := by
    intro i _ j _ he
    have h1 : i/L = j/L := congrArg Prod.fst he
    have h2 : (q*i)%L = (q*j)%L := congrArg Prod.snd he
    have hmod : i ≡ j [MOD L] := Nat.ModEq.cancel_left_of_coprime hc h2
    change i%L = j%L at hmod
    calc
      i = i%L+L*(i/L) := (Nat.mod_add_div i L).symm
      _ = j%L+L*(j/L) := by rw [h1,hmod]
      _ = j := Nat.mod_add_div j L
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  change S.card ≤ ((Finset.range T) ×ˢ B).card at hcard
  rwa [Finset.card_product,Finset.card_range] at hcard


end A077223

namespace A077223

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- The sieve selection theorem. A periodic collection of middle-prime
bad residues is avoided on a progression, simultaneously with all far
square divisors in the needed windows. -/
theorem sparse_centers (Q L : ℕ) (hQ : 0 < Q) (hL : 1500000 ≤ L)
    (hcop : Nat.gcd L (2*Q) = 1) (B : Finset ℕ)
    (hB : B.card*100000000 ≤ L) (N0 : ℕ) :
    ∃ k N : ℕ, N0 < k ∧ 2000000 ≤ k ∧ L ≤ 2*k ∧ k ≤ N ∧ Q∣k ∧
      (∀ r, 1 ≤ r → 20000*(periodicBad L B (2*k-r) (2*k+r)).card ≤ r) ∧
      (∀ x, 2*k-1500000 ≤ x → x ≤ 2*k+1500000 → x%L ∉ B) ∧
      (∀ r, 1 ≤ r → r ≤ 3*k →
        20000*(tailBad (5*N) (100000000*Q) (5*N) ∩
          Finset.Icc (2*k-r) (2*k+r)).card ≤ r) ∧
      (∀ x ∈ tailBad (5*N) (100000000*Q) (5*N),
        ¬(x-1500000 ≤ 2*k ∧ 2*k ≤ x+1500000)) := by
  classical
  have hLpos : 0 < L := by omega
  let R := 100000000*Q
  let J0 := N0+L+2000000+1
  let T := 4*(J0+R+1)
  let M := L*T
  let N := Q*M
  let J := Finset.range M
  let D := radResid L B ∪ locResid L 1500000 B
  let Jp := J.filter (fun j => ((2*Q)*j)%L ∈ D)
  let Bad := tailBad (5*N) R (5*N)
  let Jr := J.filter (fun j => ∃ r, 1 ≤ r ∧ r ≤ 3*(Q*j) ∧
    r < 20000*(Bad ∩ Finset.Icc (2*(Q*j)-r) (2*(Q*j)+r)).card)
  let Jl := J.filter (fun j => ∃ b ∈ Bad, b-1500000 ≤ 2*(Q*j) ∧ 2*(Q*j) ≤ b+1500000)
  let Js := Finset.range J0
  have hT : 4*J0 ≤ T := Nat.mul_le_mul_left _ ((Nat.le_add_right J0 R).trans (Nat.le_add_right _ 1))
  have hTM : T ≤ M := by dsimp [M]; exact Nat.le_mul_of_pos_left _ hLpos
  have hMpos : 0 < M := Nat.mul_pos hLpos (by dsimp [T]; omega)
  have hMN : M ≤ N := by dsimp [N]; exact Nat.le_mul_of_pos_left _ hQ
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hRN : R ≤ 5*N := by dsimp [T] at hTM; omega
  have hD1 := radial_residue_count L 100000000 hLpos (by decide) B hB
  have hD2 := local_residue_count L 100000000 1500000 hLpos (by decide) hL B hB
  have hD : D.card ≤ (radResid L B).card+(locResid L 1500000 B).card :=
    Finset.card_union_le _ _
  have hddiv := Nat.div_mul_le_self (5*L) 100000000
  have hDquarter : 4*D.card ≤ L := by omega
  have hp := progression_count L T (2*Q) hLpos hcop D
  change Jp.card ≤ T*D.card at hp
  have hpquarter : 4*Jp.card ≤ M := by
    calc
      4*Jp.card ≤ 4*(T*D.card) := Nat.mul_le_mul_left _ hp
      _ = T*(4*D.card) := by ac_rfl
      _ ≤ T*L := Nat.mul_le_mul_left _ hDquarter
      _ = M := by dsimp [M]; exact Nat.mul_comm _ _
  let Cr := Jr.image (fun j=>2*(Q*j))
  let Cl := Jl.image (fun j=>2*(Q*j))
  have hinj : Function.Injective (fun j : ℕ=>2*(Q*j)) := by
    intro x y he
    change 2*(Q*x) = 2*(Q*y) at he
    have hxy : Q*x = Q*y := Nat.eq_of_mul_eq_mul_left (by decide) he
    exact Nat.eq_of_mul_eq_mul_left hQ hxy
  have hCr : Cr.card = Jr.card := Finset.card_image_of_injective _ hinj
  have hCl : Cl.card = Jl.card := Finset.card_image_of_injective _ hinj
  have hrw : ∀ c ∈ Cr, ∃ r, 1 ≤ r ∧
    r < 20000*(Bad ∩ Finset.Icc (c-r) (c+r)).card := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_,r,hr,_,hbad⟩ := Finset.mem_filter.mp hj
    exact ⟨r,hr,hbad⟩
  let r := fun c : ℕ => if hc : c ∈ Cr then Classical.choose (hrw c hc) else 1
  have hr : ∀ c ∈ Cr, 1 ≤ r c := by
    intro c hc
    simp only [r,dif_pos hc]
    exact (Classical.choose_spec (hrw c hc)).1
  have hrbad : ∀ c ∈ Cr, r c < 20000*
    (Bad ∩ Finset.Icc (c-r c) (c+r c)).card := by
    intro c hc
    simp only [r,dif_pos hc]
    exact (Classical.choose_spec (hrw c hc)).2
  have hrl := far_radial_count N R hR hRN Cr r hr hrbad
  rw [hCr] at hrl
  have hlw : ∀ c ∈ Cl, ∃ b ∈ Bad, b-1500000 ≤ c ∧ c ≤ b+1500000 := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hj).2
  have hll := far_local_count N R 1500000 hR hRN Cl hlw
  rw [hCl] at hll
  have hfrac : 5*N/R = 5*M/100000000 := by
    dsimp [N,R]
    rw [show 5*(Q*M) = (5*M)*Q by ac_rfl, Nat.mul_div_mul_right _ _ hQ]
  rw [hfrac] at hrl hll
  have hmdiv := Nat.div_mul_le_self (5*M) 100000000
  have hfquarter : 4*(Jr.card+Jl.card) ≤ M := by omega
  have hsquarter : 4*Js.card ≤ M := by dsimp [Js]; rw [Finset.card_range]; exact hT.trans hTM
  let excluded := (Jp∪Jr)∪(Jl∪Js)
  have hex1 := Finset.card_union_le Jp Jr
  have hex2 := Finset.card_union_le Jl Js
  have hex3 : excluded.card ≤ (Jp∪Jr).card+(Jl∪Js).card := Finset.card_union_le _ _
  have hexc : excluded.card < M := by omega
  have hJ : J.card = M := Finset.card_range _
  have hnonempty : (J \ excluded).Nonempty := by
    have hcard := Finset.card_le_card_sdiff_add_card (s:=J) (t:=excluded)
    apply Finset.card_pos.mp
    omega
  obtain ⟨j,hj⟩ := hnonempty
  obtain ⟨hjJ,hjex⟩ := Finset.mem_sdiff.mp hj
  have hjM := Finset.mem_range.mp hjJ
  have hjp : j ∉ Jp := by intro h; exact hjex (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))
  have hjr : j ∉ Jr := by intro h; exact hjex (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hjl : j ∉ Jl := by intro h; exact hjex (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl h))))
  have hjs : j ∉ Js := by intro h; exact hjex (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr h))))
  have hjlo : J0 ≤ j := by
    by_contra! h
    exact hjs (Finset.mem_range.mpr h)
  let k := Q*j
  have hjk : j ≤ k := Nat.le_mul_of_pos_left _ hQ
  have hkN : k ≤ N := Nat.mul_le_mul_left _ (by omega)
  have hconst : 2000000 ≤ J0 := (Nat.le_add_left 2000000 (N0+L)).trans (Nat.le_add_right _ 1)
  have hLJ : L ≤ J0 := ((Nat.le_add_left L N0).trans (Nat.le_add_right _ 2000000)).trans (Nat.le_add_right _ 1)
  have hklo : 2000000 ≤ k := hconst.trans (hjlo.trans hjk)
  have hcL : L ≤ 2*k := (hLJ.trans (hjlo.trans hjk)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hN0J : N0 < J0 := ((Nat.le_add_right N0 L).trans (Nat.le_add_right _ 2000000)).trans_lt (Nat.lt_succ_self _)
  have hmod : (2*Q)*j = 2*k := by dsimp [k]; ac_rfl
  have hpnot : (2*k)%L ∉ D := by
    intro he
    apply hjp
    apply Finset.mem_filter.mpr
    exact ⟨hjJ,by rwa [hmod]⟩
  refine ⟨k,N,hN0J.trans_le (hjlo.trans hjk),hklo,hcL,hkN,⟨j,rfl⟩,?_,?_,?_,?_⟩
  · intro r hr
    by_contra! hbad
    apply hpnot
    apply Finset.mem_union.mpr
    exact Or.inl (radial_residue_mem L 100000000 (2*k) r hLpos (by decide) hcL hr B hB hbad)
  · intro x hlo hhi hbad
    apply hpnot
    apply Finset.mem_union.mpr
    exact Or.inr (local_residue_mem L 1500000 (2*k) x hLpos hL hcL B ⟨hlo,hhi,hbad⟩)
  · intro r hr hrk
    by_contra! hbad
    apply hjr
    apply Finset.mem_filter.mpr
    exact ⟨hjJ,r,hr,hrk,hbad⟩
  · intro x hx hw
    apply hjl
    apply Finset.mem_filter.mpr
    exact ⟨hjJ,x,hx,hw⟩


end A077223

open scoped BigOperators

namespace A077223

def LargePrimeBad (x : ℕ) : Prop :=
  ∃ p, 100000000 < p ∧ Nat.Prime p ∧ p*p∣x

def AlignedSparse (k : ℕ) : Prop :=
  2000000 ≤ k ∧
  (∀ p, Nat.Prime p → 3 ≤ p → p ≤ 100000000 → p*p∣k) ∧
  (∀ x, 2*k-1500000 ≤ x → x ≤ 2*k+1500000 → ¬LargePrimeBad x) ∧
  (∀ r, 1 ≤ r → r ≤ 3*k → ∀ X : Finset ℕ,
    (∀ x ∈ X, 1 ≤ x ∧ 2*k-r ≤ x ∧ x ≤ 2*k+r ∧ LargePrimeBad x) →
    10000*X.card ≤ r)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem aligned_sparse_exists (N0 : ℕ) : ∃ k > N0, AlignedSparse k := by
  classical
  let P : ℕ := 100000000
  let S := (Finset.Icc 3 P).filter Nat.Prime
  let Q0 := ∏ p ∈ S, p*p
  have hS : ∀ p ∈ S, 3 ≤ p ∧ p ≤ P ∧ Nat.Prime p := by
    intro p hp
    obtain ⟨hpI,hprime⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Icc.mp hpI).1,(Finset.mem_Icc.mp hpI).2,hprime⟩
  have hQ0 : 0 < Q0 := by
    apply Finset.prod_pos
    intro p hp
    have h := (hS p hp).1
    exact Nat.mul_pos (by omega) (by omega)
  have h3mem : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by decide⟩,by decide⟩
  have hQ09 : 9 ≤ Q0 := Nat.le_of_dvd hQ0 (Finset.dvd_prod_of_mem (fun p=>p*p) h3mem)
  obtain ⟨p0,hp0P,hp0⟩ := Nat.exists_infinite_primes (P+1)
  let Q := Q0^p0
  have hQ : 0 < Q := Nat.pow_pos hQ0
  have hQ0Q : Q0∣Q := dvd_pow_self _ hp0.ne_zero
  have hp0Q : p0 < Q := Nat.lt_pow_self (by omega : 1 < Q0)
  let R := P*Q
  have hPR : P ≤ R := by dsimp [R]; exact Nat.le_mul_of_pos_right _ hQ
  let T := (Finset.Icc (P+1) R).filter Nat.Prime
  let L := ∏ p ∈ T, p*p
  have hT : ∀ p ∈ T, P < p ∧ p ≤ R ∧ Nat.Prime p := by
    intro p hp
    obtain ⟨hpI,hprime⟩ := Finset.mem_filter.mp hp
    exact ⟨by have h := (Finset.mem_Icc.mp hpI).1; omega,(Finset.mem_Icc.mp hpI).2,hprime⟩
  have hLpos : 0 < L := by
    apply Finset.prod_pos
    intro p hp
    have h := (hT p hp).1
    exact Nat.mul_pos (by omega) (by omega)
  have hQR : Q ≤ R := Nat.le_mul_of_pos_left _ (by decide : 0 < P)
  have hp0T : p0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp0P,hp0Q.le.trans hQR⟩,hp0⟩
  have hLbig : 1500000 ≤ L := by
    have hpd : p0*p0∣L := Finset.dvd_prod_of_mem (fun p=>p*p) hp0T
    have hple := Nat.le_of_dvd hLpos hpd
    have hppl : p0 ≤ p0*p0 := Nat.le_mul_of_pos_right _ (by omega)
    have hlow : 1500000 ≤ p0 := by dsimp [P] at hp0P; omega
    exact hlow.trans (hppl.trans hple)
  have hcop : Nat.Coprime L (2*Q) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hpT := hT p hp
      have hc := (Nat.coprime_primes hpT.2.2 Nat.prime_two).mpr (by dsimp [P] at hpT; omega)
      simpa [pow_two] using hc.pow_left 2
    · apply Nat.Coprime.pow_right
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have hpT := hT p hp
      have hqS := hS q hq
      simpa [pow_two] using Nat.coprime_pow_primes 2 2 hpT.2.2 hqS.2.2 (by omega)
  let B := (Finset.range L).filter (fun m => ∃ p ∈ T, p*p∣m)
  have hpL : ∀ p ∈ T, p*p∣L := fun p hp => Finset.dvd_prod_of_mem (fun p=>p*p) hp
  have hB : B.card*P ≤ L := by
    let f := fun m : ℕ => if m = 0 then L else m
    have hcard : B.card ≤ (tailBad L P R).card := by
      apply Finset.card_le_card_of_injOn f
      · intro m hm
        change m ∈ B at hm
        obtain ⟨hmL,p,hp,hdiv⟩ := Finset.mem_filter.mp hm
        have hmL' := Finset.mem_range.mp hmL
        have ht := hT p hp
        change f m ∈ tailBad L P R
        unfold tailBad
        apply Finset.mem_filter.mpr
        have hfm : 1 ≤ f m ∧ f m ≤ L := by dsimp [f]; split <;> omega
        refine ⟨Finset.mem_Icc.mpr hfm,p,Finset.mem_Icc.mpr ⟨by omega,ht.2.1⟩,?_⟩
        dsimp [f]
        split
        · exact hpL p hp
        · exact hdiv
      · intro m hm n hn he
        change m ∈ B at hm
        change n ∈ B at hn
        have hmL := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hnL := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        dsimp [f] at he
        split at he <;> split at he <;> omega
    have htail := tail_count L P R (by decide) hPR
    have hle : B.card ≤ L/P := hcard.trans ((Nat.le_add_right _ _).trans htail)
    exact (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)
  have hmid : ∀ x p, P < p → p ≤ R → Nat.Prime p → p*p∣x → x%L ∈ B := by
    intro x p hpP hpR hprime hd
    have hp : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hpR⟩,hprime⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hLpos),p,hp,
      (Nat.dvd_mod_iff (hpL p hp)).mpr hd⟩
  obtain ⟨k,N,hk0,hklo,hkL,hkN,hQk,hmrad,hmloc,hfrad,hfloc⟩ :=
    sparse_centers Q L hQ hLbig hcop B hB N0
  refine ⟨k,hk0,hklo,?_,?_,?_⟩
  · intro p hp hp3 hpP
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3,hpP⟩,hp⟩
    exact ((Finset.dvd_prod_of_mem (fun p=>p*p) hpS).trans hQ0Q).trans hQk
  · intro x hlo hhi hbad
    obtain ⟨p,hp,hrime,hdiv⟩ := hbad
    by_cases hpR : p ≤ R
    · exact hmloc x hlo hhi (hmid x p hp hpR hrime hdiv)
    · have hxpos : 0 < x := by omega
      have hxN : x ≤ 5*N := by omega
      have hpx : p ≤ x := (Nat.le_mul_of_pos_right _ hrime.pos).trans (Nat.le_of_dvd hxpos hdiv)
      have hxB : x ∈ tailBad (5*N) R (5*N) := by
        unfold tailBad
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxpos,hxN⟩,p,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hdiv⟩
      exact hfloc x hxB ⟨Nat.sub_le_iff_le_add.mpr hhi,Nat.sub_le_iff_le_add.mp hlo⟩
  · intro r hr hrk X hX
    let A := periodicBad L B (2*k-r) (2*k+r)
    let F := tailBad (5*N) R (5*N) ∩ Finset.Icc (2*k-r) (2*k+r)
    have hsub : X⊆A∪F := by
      intro x hx
      obtain ⟨hxpos,hlo,hhi,p,hp,hprime,hd⟩ := hX x hx
      by_cases hpR : p ≤ R
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,hmid x p hp hpR hprime hd⟩))
      · have hxN : x ≤ 5*N := by omega
        have hpx : p ≤ x := (Nat.le_mul_of_pos_right _ hprime.pos).trans (Nat.le_of_dvd hxpos hd)
        have hxB : x ∈ tailBad (5*N) R (5*N) := by
          unfold tailBad
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxpos,hxN⟩,p,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hd⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxB,Finset.mem_Icc.mpr ⟨hlo,hhi⟩⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A F)
    have h1 := hmrad r hr
    have h2 := hfrad r hr hrk
    change 20000*A.card ≤ r at h1
    change 20000*F.card ≤ r at h2
    omega


end A077223

namespace A077223

lemma shift_dvd_iff (k d : ℕ) (s : ℤ) (hk : d∣k)
    (hs : 0 ≤ 2*(k:ℤ)+s) :
    d∣((2*(k:ℤ)+s).toNat) ↔ d∣s.natAbs := by
  have hd : d∣2*k := dvd_mul_of_dvd_right hk 2
  let x := (2*(k:ℤ)+s).toNat
  change d∣x ↔ d∣s.natAbs
  by_cases hsign : 0 ≤ s
  · have he : x = 2*k+s.natAbs := by dsimp [x]; omega
    rw [he]
    exact (Nat.dvd_add_iff_right hd).symm
  · have he : 2*k = x+s.natAbs := by dsimp [x]; omega
    constructor
    · intro hx
      apply (Nat.dvd_add_iff_right hx).mpr
      rwa [← he]
    · intro habs
      apply (Nat.dvd_add_iff_left habs).mpr
      rwa [← he]

lemma prime_ge_three_of_odd_dvd (p x : ℕ) (hp : Nat.Prime p)
    (hx : x%2 = 1) (hd : p*p∣x) : 3 ≤ p := by
  have h2 := hp.two_le
  by_contra! hlt
  have he : p = 2 := by omega
  rw [he] at hd
  have hh : 2∣x := (show 2∣2*2 by decide).trans hd
  omega

lemma aligned_pattern (k : ℕ) (hk : AlignedSparse k)
    (s : ℤ) (hs : s%2 = 1) (habs : s.natAbs ≤ 1500000) :
    Squarefree ((2*(k:ℤ)+s).toNat) ↔ Squarefree s.natAbs := by
  have hklo := hk.1
  have hxnonneg : 0 ≤ 2*(k:ℤ)+s := by omega
  let x := (2*(k:ℤ)+s).toNat
  have hxodd : x%2 = 1 := by dsimp [x]; omega
  have hsodd : s.natAbs%2 = 1 := by omega
  have hxlo : 2*k-1500000 ≤ x := by dsimp [x]; omega
  have hxhi : x ≤ 2*k+1500000 := by dsimp [x]; omega
  change Squarefree x ↔ Squarefree s.natAbs
  rw [Nat.squarefree_iff_prime_squarefree,Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    have hp3 := prime_ge_three_of_odd_dvd p s.natAbs hp hsodd hd
    have hpp := Nat.le_of_dvd (show 0 < s.natAbs by omega) hd
    have hple : p ≤ p*p := Nat.le_mul_of_pos_right _ hp.pos
    have hpP : p ≤ 100000000 := by omega
    have hpk := hk.2.1 p hp hp3 hpP
    exact h p hp ((shift_dvd_iff k (p*p) s hpk hxnonneg).mpr hd)
  · intro h p hp hd
    have hp3 := prime_ge_three_of_odd_dvd p x hp hxodd hd
    have hpP : p ≤ 100000000 := by
      by_contra! hlt
      exact hk.2.2.1 x hxlo hxhi ⟨p,hlt,hp,hd⟩
    have hpk := hk.2.1 p hp hp3 hpP
    exact h p hp ((shift_dvd_iff k (p*p) s hpk hxnonneg).mp hd)

/-- If all x in S are odd multiples of p² in an interval, their spacing
is at least 2p²; count by subtracting the least element. -/
lemma odd_multiple_count (p a b : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (S : Finset ℕ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b ∧ x%2 = 1 ∧ p*p∣x) :
    S.card ≤ (b-a)/(2*(p*p))+1 := by
  classical
  by_cases hne : S.Nonempty
  · let x0 := S.min' hne
    have hx0 := hS x0 (Finset.min'_mem _ _)
    have hpc : Nat.Coprime 2 (p*p) := by
      simpa [pow_two] using ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right 2
    have hpos : 0 < 2*(p*p) := Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hp.pos)
    let f := fun x : ℕ => (x-x0)/(2*(p*p))
    have hdiv : ∀ x ∈ S, 2*(p*p)∣x-x0 := by
      intro x hx
      have hx' := hS x hx
      have hxmin : x0 ≤ x := Finset.min'_le _ _ hx
      apply hpc.mul_dvd_of_dvd_of_dvd
      · omega
      · exact Nat.dvd_sub hx'.2.2.2 hx0.2.2.2
    have hcard : S.card ≤ (Finset.range ((b-a)/(2*(p*p))+1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        change x ∈ S at hx
        have hx' := hS x hx
        have hxmin : x0 ≤ x := Finset.min'_le _ _ hx
        have hh : x-x0 ≤ b-a := by omega
        have hle := Nat.div_le_div_right hh (c:=2*(p*p))
        exact Finset.mem_range.mpr (by change f x < _; dsimp [f]; omega)
      · intro x hx y hy he
        change x ∈ S at hx
        change y ∈ S at hy
        have hxmin : x0 ≤ x := Finset.min'_le _ _ hx
        have hymin : x0 ≤ y := Finset.min'_le _ _ hy
        have hxdiv := hdiv x hx
        have hydiv := hdiv y hy
        change (x-x0)/(2*(p*p)) = (y-x0)/(2*(p*p)) at he
        have hxe : ((x-x0)/(2*(p*p)))*(2*(p*p)) = x-x0 := Nat.div_mul_cancel hxdiv
        have hye : ((y-x0)/(2*(p*p)))*(2*(p*p)) = y-x0 := Nat.div_mul_cancel hydiv
        rw [he,hye] at hxe
        omega
    rwa [Finset.card_range] at hcard
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]


end A077223

open scoped BigOperators
namespace A077223

def smallPrimes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41}

lemma prime_small_mem (p : ℕ) (h3 : 3 ≤ p) (h41 : p ≤ 41) (hp : Nat.Prime p) :
    p ∈ smallPrimes := by
  have h : ∀ p : Fin 42, 3 ≤ p.val → Nat.Prime p.val → p.val ∈ smallPrimes := by
    unfold smallPrimes
    decide +kernel
  exact h ⟨p,by omega⟩ h3 hp

lemma reciprocal_telescoping (j : ℕ) (hj : 1 ≤ j) :
    (1:ℚ)/((2*(j:ℚ)+1)^2) ≤ 1/(4*(j:ℚ)) - 1/(4*((j:ℚ)+1)) := by
  have hjq : (0:ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj1 : (0:ℚ) < (j:ℚ)+1 := by linarith
  have h2 : (0:ℚ) < 2*(j:ℚ)+1 := by linarith
  field_simp
  nlinarith

set_option maxHeartbeats 1000000 in
lemma prime_reciprocal_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) :
    (∑ p ∈ S, (1:ℚ)/(p:ℚ)^2) ≤ (21:ℚ)/100 := by
  classical
  let A := S.filter (fun p=>p ≤ 41)
  let B := S.filter (fun p=>41 < p)
  have hsub : A⊆smallPrimes := by
    intro p hp
    obtain ⟨hpS,hp41⟩ := Finset.mem_filter.mp hp
    have hh := hS p hpS
    exact prime_small_mem p hh.2 hp41 hh.1
  have hA : (∑ p ∈ A, (1:ℚ)/(p:ℚ)^2) ≤ ∑ p ∈ smallPrimes, (1:ℚ)/(p:ℚ)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => div_nonneg (by norm_num) (sq_nonneg _))
  let f := fun p : ℕ => (p-1)/2-21
  let J := B.image f
  have hodd : ∀ p ∈ B, p%2 = 1 := by
    intro p hp
    obtain ⟨hpS,hp41⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp',hp3⟩ := hS p hpS
    obtain ⟨n,hn⟩ := hp'.odd_of_ne_two (by omega)
    omega
  have hf : ∀ p ∈ B, p = 2*(f p+21)+1 := by
    intro p hp
    have hpo := hodd p hp
    have hp41 := (Finset.mem_filter.mp hp).2
    dsimp [f]
    omega
  have hfi : (B:Set ℕ).InjOn f := by
    intro p hp q hq he
    change p ∈ B at hp
    change q ∈ B at hq
    rw [hf p hp,hf q hq,he]
  have hjB : J⊆Finset.range (S.sup id + 1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    have hpS := (Finset.mem_filter.mp hp).1
    have hle : p ≤ S.sup id := Finset.le_sup (f:=id) hpS
    dsimp [f]
    exact Finset.mem_range.mpr (by omega)
  let g := fun d : ℕ => (1:ℚ)/(4*((d+21:ℕ):ℚ))
  have hBsum : (∑ p ∈ B, (1:ℚ)/(p:ℚ)^2) ≤ 1/84 := by
    calc
      (∑ p ∈ B, (1:ℚ)/(p:ℚ)^2) =
          ∑ p ∈ B, (1:ℚ)/((2*((f p+21:ℕ):ℚ)+1)^2) := by
        apply Finset.sum_congr rfl
        intro p hp
        conv_lhs => rw [hf p hp]
        push_cast
        rfl
      _= ∑ d ∈ J, (1:ℚ)/((2*((d+21:ℕ):ℚ)+1)^2) := by
        rw [Finset.sum_image hfi]
      _ ≤ ∑ d ∈ J, (g d-g (d+1)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hh := reciprocal_telescoping (d+21) (by omega)
        dsimp [g]
        push_cast at hh ⊢
        simpa only [add_assoc, add_comm, add_left_comm] using hh
      _ ≤ ∑ d ∈ Finset.range (S.sup id+1), (g d-g (d+1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hjB
        intro d _ _
        dsimp [g]
        push_cast
        have hd : (0:ℚ) ≤ d := by positivity
        have hpos : (0:ℚ) < 4*((d:ℚ)+21) := by linarith
        have hpos2 : (0:ℚ) < 4*((d:ℚ)+1+21) := by linarith
        field_simp
        linarith
      _ = g 0-g (S.sup id+1) := by
        have h : ∀ n, (∑ d ∈ Finset.range n, (g d-g (d+1))) = g 0-g n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ,ih]; ring
        exact h _
      _ ≤ 1/84 := by
        have hg : (0:ℚ) ≤ g (S.sup id+1) := by
          dsimp [g]
          exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le _))
        have hg0 : g 0 = 1/84 := by norm_num [g]
        linarith
  have hsum : (∑ p ∈ S, (1:ℚ)/(p:ℚ)^2) =
      (∑ p ∈ A, (1:ℚ)/(p:ℚ)^2)+(∑ p ∈ B, (1:ℚ)/(p:ℚ)^2) := by
    dsimp [A,B]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p=>p ≤ 41)]
    congr 1
    apply Finset.sum_congr
    · ext p
      simp
    · simp
  have hsmall : (∑ p ∈ smallPrimes, (1:ℚ)/(p:ℚ)^2)+1/84 ≤ 21/100 := by
    norm_num [smallPrimes,Finset.sum_insert]
  linarith


end A077223

open scoped BigOperators
namespace A077223

lemma prime_radius_bound (e p : ℕ) (he : 20000 ≤ e) (hp : p*p ≤ 45*e) :
    p ≤ 48*e/1000 := by
  by_contra! h
  have hh : 48*e < 1000*p := by omega
  have hs := Nat.mul_self_lt_mul_self hh
  have he2 := Nat.mul_le_mul_left e he
  nlinarith only [hs,he2,hp]

set_option maxHeartbeats 2000000 in
/-- Union bound using the reciprocal-square estimate and spacing lemma. -/
lemma small_union_bound (a b M : ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ b ∧ x%2 = 1 ∧
      ∃ p ≤ M, Nat.Prime p ∧ 3 ≤ p ∧ p*p∣x) :
    (X.card:ℚ) ≤ (21:ℚ)/200*(b-a:ℕ)+(M:ℚ)/2 := by
  classical
  let J := (Finset.Icc 3 M).filter Nat.Prime
  let Y := fun p : ℕ => X.filter (fun x=>p*p∣x)
  have hJ : ∀ p ∈ J, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ M := by
    intro p hp
    obtain ⟨hI,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3,hpM⟩ := Finset.mem_Icc.mp hI
    exact ⟨hp',hp3,hpM⟩
  have hsub : X⊆J.biUnion Y := by
    intro x hx
    obtain ⟨_,_,_,p,hpM,hp,hp3,hdiv⟩ := hX x hx
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3,hpM⟩,hp⟩,
      Finset.mem_filter.mpr ⟨hx,hdiv⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcq : (X.card:ℚ)≤∑ p ∈ J, ((Y p).card:ℚ) := by exact_mod_cast hc
  have hsum : (∑ p ∈ J, ((Y p).card:ℚ))≤
      ∑ p ∈ J, (((b-a:ℕ):ℚ)/(2*(p:ℚ)^2)+1) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp',hp3,hpM⟩ := hJ p hp
    have h := odd_multiple_count p a b hp' hp3 (Y p) (by
      intro x hx
      obtain ⟨hxX,hdiv⟩ := Finset.mem_filter.mp hx
      obtain ⟨ha,hb,hodd,_⟩ := hX x hxX
      exact ⟨ha,hb,hodd,hdiv⟩)
    have h' : ((Y p).card:ℚ) ≤ ((b-a)/(2*(p*p)):ℕ)+1 := by exact_mod_cast h
    have hdiv : (((b-a)/(2*(p*p)):ℕ):ℚ) ≤ ((b-a:ℕ):ℚ)/(2*(p:ℚ)^2) := by
      have hh := (Nat.cast_div_le (α:=ℚ) (m:=b-a) (n:=2*(p*p)))
      push_cast at hh
      simpa [pow_two] using hh
    linarith
  have hprime := prime_reciprocal_sum J (fun p hp => ⟨(hJ p hp).1,(hJ p hp).2.1⟩)
  have hJsub : J⊆(paritySet M 1).erase 1 := by
    intro p hp
    obtain ⟨hp',hp3,hpM⟩ := hJ p hp
    obtain ⟨j,hj⟩ := hp'.odd_of_ne_two (by omega)
    exact Finset.mem_erase.mpr ⟨by omega,mem_paritySet.mpr ⟨by omega,hpM,by omega⟩⟩
  have hJcard := Finset.card_le_card hJsub
  have hM : (J.card:ℚ) ≤ (M:ℚ)/2 := by
    by_cases hm : 1 ≤ M
    · have h1 : 1 ∈ paritySet M 1 := mem_paritySet.mpr ⟨by omega,hm,rfl⟩
      rw [Finset.card_erase_of_mem h1,card_paritySet] at hJcard
      have hn : 2*J.card ≤ M := by omega
      have hq : (2:ℚ)*(J.card:ℚ) ≤ M := by exact_mod_cast hn
      linarith
    · have hJ0 : J=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := hJ p hp
        omega
      have hm0 : M = 0 := by omega
      simp [hJ0,hm0]
  have heq : (∑ p ∈ J, (((b-a:ℕ):ℚ)/(2*(p:ℚ)^2)+1)) =
      ((b-a:ℕ):ℚ)/2*(∑ p ∈ J, (1:ℚ)/(p:ℚ)^2)+(J.card:ℚ) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [heq] at hsum
  have hW : (0:ℚ) ≤ ((b-a:ℕ):ℚ) := by exact_mod_cast Nat.zero_le _
  have hmulp := mul_le_mul_of_nonneg_left hprime (show (0:ℚ) ≤ ((b-a:ℕ):ℚ)/2 by linarith)
  linarith

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem aligned_good (k : ℕ) (hk : AlignedSparse k) : GoodCenter k := by
  classical
  refine ⟨hk.1,fun s hs habs=>aligned_pattern k hk s hs habs,?_⟩
  intro n hn hnk
  let e := 20000+(k-n)/20
  change ∀ (lo hi : ℤ) (xs : List ℕ), xs.Nodup →
      (∀ x ∈ xs, lo ≤ (x:ℤ) ∧ (x:ℤ) ≤ hi ∧ x%2 = 1 ∧ ¬Squarefree x) →
      10*(hi-lo) ≤ 43*(e:ℤ) → 2*(k:ℤ)-45*(e:ℤ) ≤ lo →
      hi ≤ 2*(k:ℤ)+45*(e:ℤ) → xs.length ≤ e/2
  intro lo hi xs hd hx hwidth hlo hhi
  have he : 20000 ≤ e := by dsimp [e]; omega
  have hklo := hk.1
  let X := xs.toFinset
  let A := X.filter (fun x=>¬LargePrimeBad x)
  let B := X.filter LargePrimeBad
  have hcard : X.card = xs.length := List.toFinset_card_of_nodup hd
  have hsplit : B.card+A.card = X.card := Finset.card_filter_add_card_filter_not (s:=X) LargePrimeBad
  have hX : ∀ x ∈ X, lo ≤ (x:ℤ) ∧ (x:ℤ) ≤ hi ∧ x%2 = 1 ∧ ¬Squarefree x := by
    intro x hxX
    exact hx x (List.mem_toFinset.mp hxX)
  have hr : 45*e ≤ 3*k := by dsimp [e]; omega
  have hb := hk.2.2.2 (45*e) (by omega) hr B (by
    intro x hxB
    obtain ⟨hxX,hlarge⟩ := Finset.mem_filter.mp hxB
    obtain ⟨hxlo,hxhi,hodd,_⟩ := hX x hxX
    exact ⟨by omega,by omega,by omega,hlarge⟩)
  let a := lo.toNat
  let b := hi.toNat
  let M := 48*e/1000
  have hs : ∀ x ∈ A, a ≤ x ∧ x ≤ b ∧ x%2 = 1 ∧
      ∃ p ≤ M, Nat.Prime p ∧ 3 ≤ p ∧ p*p∣x := by
    intro x hxA
    obtain ⟨hxX,hnlarge⟩ := Finset.mem_filter.mp hxA
    obtain ⟨hxlo,hxhi,hodd,hbad⟩ := hX x hxX
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push_neg at hbad
    obtain ⟨p,hp,hdiv⟩ := hbad
    have hp3 := prime_ge_three_of_odd_dvd p x hp hodd hdiv
    have hpP : p ≤ 100000000 := by
      by_contra! h
      exact hnlarge ⟨p,h,hp,hdiv⟩
    have hpk := hk.2.1 p hp hp3 hpP
    let s : ℤ := (x:ℤ)-2*(k:ℤ)
    have hs0 : 0 ≤ 2*(k:ℤ)+s := by dsimp [s]; omega
    have hxe : (2*(k:ℤ)+s).toNat = x := by dsimp [s]; omega
    have hdivs := (shift_dvd_iff k (p*p) s hpk hs0).mp (by rwa [hxe])
    have hpos : 0 < s.natAbs := by dsimp [s]; omega
    have hps : p*p ≤ s.natAbs := Nat.le_of_dvd hpos hdivs
    have hsbound : s.natAbs ≤ 45*e := by dsimp [s]; omega
    have hpM : p ≤ M := prime_radius_bound e p he (hps.trans hsbound)
    exact ⟨by dsimp [a]; omega,by dsimp [b]; omega,hodd,p,hpM,hp,hp3,hdiv⟩
  have hsmall := small_union_bound a b M A hs
  by_cases hxs : xs=[]
  · simp [hxs]
  have hnon : X.Nonempty := by
    cases xs with
    | nil => contradiction
    | cons x xs => exact ⟨x,by simp [X]⟩
  obtain ⟨x,hxX⟩ := hnon
  have hxi := hX x hxX
  have hw : 10*(b-a) ≤ 43*e := by dsimp [a,b]; omega
  have hM : 1000*M ≤ 48*e := by dsimp [M]; omega
  have hwq : (10:ℚ)*((b-a:ℕ):ℚ) ≤ 43*(e:ℚ) := by exact_mod_cast hw
  have hMq : (1000:ℚ)*(M:ℚ) ≤ 48*(e:ℚ) := by exact_mod_cast hM
  have hbq : (10000:ℚ)*(B.card:ℚ) ≤ 45*(e:ℚ) := by exact_mod_cast hb
  have hsplq : (B.card:ℚ)+(A.card:ℚ) = (xs.length:ℚ) := by exact_mod_cast hsplit.trans hcard
  have hlenq : (2:ℚ)*(xs.length:ℚ) ≤ e := by linarith
  have hnlen : 2*xs.length ≤ e := by exact_mod_cast hlenq
  omega

theorem good_centers_infinite : H1 := by
  intro N
  obtain ⟨k,hk,hs⟩ := aligned_sparse_exists N
  exact ⟨k,hk,aligned_good k hs⟩


end A077223

namespace A077223

def locL (k n : ℕ) : ℕ := 100+(k-n)/5
def locU (k n : ℕ) : ℕ := 50+(k-n)/10

lemma locL_rel {k j n : ℕ} (hj : j ≤ n) (hn : n ≤ k) :
    locL k j ≤ locL k n+(n-j)/5+1 := by dsimp [locL]; omega

lemma locU_rel {k j n : ℕ} (hj : j ≤ n) (hn : n ≤ k) :
    locU k j ≤ locU k n+(n-j)/10+1 := by dsimp [locU]; omega

lemma local_prime_radius (D p : ℕ) (hD : 500 ≤ D) (hp : p*p ≤ 15*D) :
    p ≤ 18*D/100 := by
  by_contra! h
  have hh : 18*D < 100*p := by omega
  have hs := Nat.mul_self_lt_mul_self hh
  have he2 := Nat.mul_le_mul_left D hD
  nlinarith only [hs,he2,hp]

/-- A bad-odd-sum count using only the local translated pattern. -/
lemma offset_bad_count (k D lo hi : ℕ) (hk : GoodCenter k) (hD : 500 ≤ D)
    (hhi : hi ≤ 1500000) (hhiD : hi ≤ 15*D)
    (xs : List ℕ) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, z < 2*k ∧ lo ≤ 2*k-z ∧ 2*k-z ≤ hi ∧ z%2 = 1 ∧ ¬Squarefree z) :
    (xs.length:ℚ) ≤ (21:ℚ)/200*((hi-lo:ℕ):ℚ)+(9:ℚ)/100*(D:ℚ) := by
  classical
  let S := xs.toFinset
  let X := S.image (fun z=>2*k-z)
  let M := 18*D/100
  have hcard : X.card = xs.length := by
    dsimp [X]
    rw [Finset.card_image_of_injOn,List.toFinset_card_of_nodup hd]
    intro i hi j hj he
    have hi' := (hx i (List.mem_toFinset.mp hi)).1
    have hj' := (hx j (List.mem_toFinset.mp hj)).1
    change 2*k-i = 2*k-j at he
    omega
  have hb := small_union_bound lo hi M X (by
    intro x hX
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hzlt,hzlo,hzhi,hodd,hbad⟩ := hx z (List.mem_toFinset.mp hz)
    let s : ℤ := (z:ℤ)-2*(k:ℤ)
    have hsa : s.natAbs = 2*k-z := by dsimp [s]; omega
    have hso : s%2 = 1 := by dsimp [s]; omega
    have hsz : (2*(k:ℤ)+s).toNat = z := by dsimp [s]; omega
    have hsabs : s.natAbs ≤ 1500000 := by rw [hsa]; omega
    have hh := hk.2.1 s hso hsabs
    rw [hsa,hsz] at hh
    have hbad' : ¬Squarefree (2*k-z) := fun h => hbad (hh.mpr h)
    rw [Nat.squarefree_iff_prime_squarefree] at hbad'
    push_neg at hbad'
    obtain ⟨p,hp,hdiv⟩ := hbad'
    have hodd' : (2*k-z)%2 = 1 := by omega
    have hp3 := prime_ge_three_of_odd_dvd p (2*k-z) hp hodd' hdiv
    have hpD : p*p ≤ 15*D := (Nat.le_of_dvd (by omega : 0 < 2*k-z) hdiv).trans (hzhi.trans hhiD)
    exact ⟨hzlo,hzhi,hodd',p,local_prime_radius D p hD hpD,hp,hp3,hdiv⟩)
  rw [hcard] at hb
  have hM : 100*M ≤ 18*D := by dsimp [M]; omega
  have hMq : (100:ℚ)*(M:ℚ) ≤ 18*(D:ℚ) := by exact_mod_cast hM
  linarith


end A077223

namespace A077223

lemma pos_window (k n D P x L1 L2 U1 : ℕ)
    (hk : 2000000 ≤ k) (hnlo : k-500000 ≤ n) (hnhi : n < k-2000)
    (hD : D ≤ 100100) (hdist : k-n < 5*D) (hPdist : P < k-n) (hDP : 2*P ≤ D)
    (hl1 : L1 ≤ D+1) (hl2 : L2 ≤ D+1) (hu1 : U1 ≤ P+1)
    (hxlo : n-2 ≤ x+L2) (hxhi : x ≤ n-1+U1) :
    let lo := 2*k-(x+n+P)
    let hi := 2*k-(x+n-1-L1)
    2*(hi-lo) ≤ 3*D+4 ∧ hi ≤ 1500000 ∧ hi ≤ 15*D ∧
      ∀ m, m ≤ n+P → n-1 ≤ m+L1 →
        x+m < 2*k ∧ lo ≤ 2*k-(x+m) ∧ 2*k-(x+m) ≤ hi := by
  dsimp
  refine ⟨by omega,by omega,by omega,?_⟩
  intro m hm hml
  omega

lemma lag_window (k n D P : ℕ)
    (hk : 2000000 ≤ k) (hnlo : k-500000 ≤ n) (hnhi : n < k-2000)
    (hD : 500 ≤ D) (hDbig : D ≤ 100100) (hdist : k-n < 5*D)
    (hDP : 2*P ≤ D) (hDP' : D ≤ 2*P+1) :
    let lo := 2*k-(2*n+P-D-1)
    let hi := 2*k-(2*n-4*D-10)
    2*(hi-lo) ≤ 7*D+21 ∧ hi ≤ 1500000 ∧ hi ≤ 15*D := by
  dsimp
  omega

lemma lag_sum_bounds (k n D P m j x Uj Uj1 Lj2 : ℕ)
    (hk : 2000000 ≤ k) (hnlo : k-500000 ≤ n) (hnhi : n < k-2000)
    (hD : 500 ≤ D) (hDbig : D ≤ 100100) (hdist : k-n < 5*D)
    (hDP : 2*P ≤ D) (hDP' : D ≤ 2*P+1)
    (hmlo : n-D-2 ≤ m) (hmhi : m+D < n)
    (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (hUj : Uj ≤ P+(n-j)/10+1)
    (hUj1 : Uj1 ≤ P+(n-(j-1))/10+1)
    (hLj2 : Lj2 ≤ D+(n-(j-2))/5+1)
    (hjup : m < j+Uj)
    (hxlo : j-2 ≤ x+Lj2) (hxhi : x ≤ j-1+Uj1) :
    let lo := 2*k-(2*n+P-D-1)
    let hi := 2*k-(2*n-4*D-10)
    x+m < 2*k ∧ lo ≤ 2*k-(x+m) ∧ 2*k-(x+m) ≤ hi := by
  dsimp
  omega


end A077223

namespace A077223

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- Analytic contraction on the large local window. The U and L bounds may
be smaller than locU and locL in the preceding history. -/
theorem local_coarse_valid (k n : ℕ) (hk : GoodCenter k)
    (hnlo : k-500000 ≤ n) (hnhi : n < k-2000)
    (U L : ℕ→ℕ)
    (hU : ∀ j ≤ n, U j ≤ locU k j)
    (hL : ∀ j ≤ n, L j ≤ locL k j)
    (hUn : U n = locU k n) (hLn : L n = locL k n) :
    ValidAt U L n := by
  have hklo := hk.1
  let D := locL k n
  let P := locU k n
  have hnK : n ≤ k := by omega
  have hD : 500 ≤ D := by dsimp [D,locL]; omega
  have hDbig : D ≤ 100100 := by dsimp [D,locL]; omega
  have hdist : k-n < 5*D := by dsimp [D,locL]; omega
  have hDP : 2*P ≤ D ∧ D ≤ 2*P+1 := by dsimp [D,P,locL,locU]; omega
  have hLn1 : L (n-1) ≤ D+1 := by
    have hh := (hL (n-1) (by omega)).trans (locL_rel (j:=n-1) (by omega) hnK)
    omega
  have hLn2 : L (n-2) ≤ D+1 := by
    have hh := (hL (n-2) (by omega)).trans (locL_rel (j:=n-2) (by omega) hnK)
    omega
  have hUn1 : U (n-1) ≤ P+1 := by
    have hh := (hU (n-1) (by omega)).trans (locU_rel (j:=n-1) (by omega) hnK)
    omega
  constructor
  · intro x hx hxpar hxlo hxhi xs hd hxs
    let lo := 2*k-(x+n+P)
    let hi := 2*k-(x+n-1-L (n-1))
    have hPdist : P < k-n := by dsimp [P,locU]; omega
    obtain ⟨hwidth,hhi,hhiD,hbounds⟩ := pos_window k n D P x (L (n-1)) (L (n-2)) (U (n-1))
      hklo hnlo hnhi hDbig hdist hPdist hDP.1 hLn1 hLn2 hUn1 hxlo hxhi
    have hb := offset_bad_count k D lo hi hk hD hhi hhiD xs hd (by
      intro z hz
      obtain ⟨m,hm,hup,hmlo,rfl,hodd,hbad⟩ := hxs z hz
      rw [hUn] at hup
      obtain ⟨hzlt,hzlo,hzhi⟩ := hbounds m hup hmlo
      exact ⟨hzlt,hzlo,hzhi,hodd,hbad⟩)
    have hwq : (2:ℚ)*((hi-lo:ℕ):ℚ) ≤ 3*(D:ℚ)+4 := by exact_mod_cast hwidth
    have hDPq : (D:ℚ) ≤ 2*(P:ℚ)+1 := by exact_mod_cast hDP.2
    have hDq : (500:ℚ) ≤ D := by exact_mod_cast hD
    have hlenq : (2:ℚ)*(xs.length:ℚ) ≤ P := by linarith only [hb,hwq,hDPq,hDq]
    have hlen : 2*xs.length ≤ P := by exact_mod_cast hlenq
    rw [hUn]
    omega
  · intro m hm hmlo hmlag xs hd hxs
    have hmlo' : n-D-2 ≤ m := by omega
    have hmlag' : m+D < n := by change m+locL k n < n; rwa [← hLn]
    let lo := 2*k-(2*n+P-D-1)
    let hi := 2*k-(2*n-4*D-10)
    obtain ⟨hw,hhi,hhiD⟩ := lag_window k n D P hklo hnlo hnhi hD hDbig hdist hDP.1 hDP.2
    have hb := offset_bad_count k D lo hi hk hD hhi hhiD xs hd (by
      intro z hz
      obtain ⟨j,x,hj2,hjn,hjp,hjup,hxlo,hxhi,rfl,hodd,hbad⟩ := hxs z hz
      have hjU := (hU j hjn).trans (locU_rel (j:=j) hjn hnK)
      have hj1U := (hU (j-1) (by omega)).trans (locU_rel (j:=j-1) (by omega) hnK)
      have hj2L := (hL (j-2) (by omega)).trans (locL_rel (j:=j-2) (by omega) hnK)
      obtain ⟨hzlt,hzlo,hzhi⟩ := lag_sum_bounds k n D P m j x (U j) (U (j-1)) (L (j-2))
        hklo hnlo hnhi hD hDbig hdist hDP.1 hDP.2 hmlo' hmlag' hj2 hjn hjU hj1U hj2L hjup hxlo hxhi
      exact ⟨hzlt,hzlo,hzhi,hodd,hbad⟩)
    have hwq : (2:ℚ)*((hi-lo:ℕ):ℚ) ≤ 7*(D:ℚ)+21 := by exact_mod_cast hw
    have hDq : (500:ℚ) ≤ D := by exact_mod_cast hD
    have hlenq : (2:ℚ)*(xs.length:ℚ) ≤ D := by linarith only [hb,hwq,hDq]
    have hlen : 2*xs.length ≤ D := by exact_mod_cast hlenq
    omega


end A077223

namespace A077223

def packedGet (code i : ℕ) : ℕ := (code >>> (16*i)) % 65536

def uCode : ℕ := 0x12a010000be00ae00ac00ac00ae00ae00ae00ae00ae00ae00ae00b200b000b000b000b000b000b000b200b200b200b200b200b000ae00ae00ae00ae00ac00ac00ac00ae00ae00aa00aa00aa00aa00a600a200a200a200a400a400a400a200a000a000a000a000a000a600a600a600a600a400a400a400a600a200a000a000a200a400a400a200a200a200a200a400a400a400a400a200a000a000a000a200a400a200a200a000a000a000a000a200a200a400a200a200a200a000a0009e009e009c009c009c009c009c009a009a009a009a00a000a200a400a200a200a200a200a200a200a200a400a200a200a200a0009e009e009e009e009e009e009e009c009c009a009a009a00980098009a009a009a009a009a009a009a00960096009600960098009800980096009400920090009000900090008e008e008e008e008e008e008e00900090009000900092009400940094009400940094009400920092009400920092009200920090008e008e008e008e008c008c008c008c008c008e008e008e008e008e008a008a008a008a008c008c008a008a008a008a008a008a008a0088008800880088008a008a008800880088008600860086008600860086008a00880088008a008a008c008a008a008a008a008a008a008800880088008600820082008200820082008200840084008200820082008200820082008200800080007e007e008000820082008200820086008600840084008400840084008600860086008800860086008c008c008c008a008a008a008c008c008c008c008a008600860086008600860084008400840084008400860086008400840084008400840084008800880088008800880088008a00880088008800880088008800880086008600860088008800880088008a008c008a008a008a008a008a008a008a008a00860084008400840084008400820080007e007e007e007e00800080007e007e007e007e007c007a007a007a00780078007800780078007a007a0078007600760076007800760074007400740074007200720072007400740074007200720072007200720072007400740076007600760072007200720072007400760076007600740074007400760076007600760076007600760074007400760076007600760074007000700070007000700070006e006c006c006c006c006c006a006a006c006c006c006c006c006c006c006a006a00680068006a006a006a006a006800680066006600660066006a006c0072007200720072007200740074007400740074007400740072007000700070006e006e006c006c006a006a006c006c006c006e006e00700070007200700070007000700072007400740074007800780078007800780076007600760078007800780078007800780076007600640044003e003c003a003a003800340034003400340034003400360036003400340034003200320032003200320032002e002e002e002e00300030002e002e002e003000300032003200340032003200320032003400320032003400320032003200320036003600360036003600360034003400360036003400340034003400340032003200320032003400340034003400340034003400320032003600360034003400340034003400320032003000300032003200320032003200300030003200340034003400340034003200320036003600360036003600360038003800380036003600380038003a003a003a003a003c003e003e003c003c003c003c003c003a0038003800380038003800360036003800340030003000300030003200340032003200320032003200340034003600360036003400340036003400340034003400340034003400340032003200340036003400340036003e0040003e003e003e003e003e003c003c003e004000400040004000400040003c003c003c003a003a003a003a003c003c003c003c003c003a003a003a003400280028002800280028002600260026002400220022002200220022002200200020002200220022002000200020002000200020002200200020002000200020002000200020001e001e00200020002000200020001e001e002000200020002000200020002000200020001e001e002200220022002200220020002000220020001e001e001e001c001a001600140014001400140016001600140014001400160016001400140012001200140014001400140014001400140012001200140012000a000a000a000a000a000a000c000c000a00080008000800080008000800080008000600060004000400060004000400060006000600060008000600060006000400020002000200020004000800080008000800080008000c000a000a000a00060006000400040004000400040004000400060006000200020002000200020000000000000000000000000002000200000000000000000000000000040004000200020002000000000000000200040002000200040004000200020002000000000002000200000000000000000002000400020002000200020000000000000000000000000002000200000000000000000000000000000002000200000000000200020000000000000002000200000000000200020000000000000002000200000000000000000000000000000002000400020002000200020000000000000002000400020002000200020000000000000002000200000000000000000000000000000004000400020002000200000000000000040004000200020002000000000000000000000002000200000000000000000000000200040002000200020002000000000000000000000002000200000000000000000000000000000002000200000000000000020002000000000002000400020002000200020000000000000002000200000000000000000000000000000002000400020002000200020000000000000002000400020002000200040004000400040004000400040002000000000000000000000004000400020002000600080008000800080008000a000a000a000a000a000800060006000400020002000200020000000000000004000400020002000200000000000000000000000200020000000000000000000000000000000200020000000000000000000200040004000400040004000400040002000200000000000200020000000000000000000000000000000400060004000400040006000600040002000200020002000200000000000000000000000200020000000000000000000000000000000200040002000200040006000400040004000200020002000200020000000000000000000200040002000200020002000000000000000400040002000200020000000000000000000200020000000000000000000000000000000200020000000000000000000000020006000400040004000400040006000200000000000200020000000000000000000000000000000200020000000000000002000200000000000200020000000000000000000000000000000200040002000200020002000000000000000200040004000400040006000600060004000400040004000200000000000000000000000200020000000000000000000000000000000400060004000400040006000600040002000200020002000200000000000000000000000200020000000000000002000600040004000400040004000400020000000000000000000200020000000000000000000000000000000200020000000000000000

def lCode : ℕ := 0x11201130114011501150116011701180119011a011b011c011d011c011d011c011d011c011d011e011f011e011f011e011f011a011b011a011b01160117011801190114011501140115011201130112011301120113011201130110011101100111011001110110011101100111010c010d010e010f01080109010801090108010901060107010601070108010901080109010401050104010501040105010401050104010501040105010601070102010301020103010001010100010100fe00ff0100010100fe00ff00fc00fd00fc00fd00fc00fd00fa00fb00fa00fb00fc00fd00fc00fd00fa00fb00f600f700f600f700f600f700f600f700f400f500f400f500f200f300f200f300f300f300f300f100f200f300f000f100ef00ef00ef00ef00ef00ef00e900e900e500e500e500e300e300e400e500e500e500e600e700e800e900e900e900e900e700e800e900ea00eb00ec00ed00ed00ed00ed00ed00e900ea00eb00eb00eb00e800e900e900e700e800e900e700e800e900e900e900e900e900e700e700e800e900e900e900e700e300e300e300e200e300e300e300e400e500e500e500e300e100e200e300e300e300e300e300e100e100e100e100e200e300e300e300e100df00e000e100e200e300e300e100e100df00df00de00df00df00df00df00df00df00df00db00db00db00dc00dd00db00db00d900d900d900da00db00da00db00dc00dd00dd00dd00dd00dd00dd00de00df00dc00dd00dd00dd00dd00de00df00df00dd00de00df00df00df00df00e000e100dd00de00df00df00df00db00db00dc00dd00dd00dd00dd00d900d900d900d900da00db00dc00dd00de00df00e000e100df00df00e000e100e100df00df00dd00dd00dd00de00df00df00df00dd00dd00dd00dd00de00df00df00e000e100e100df00dd00dd00de00df00dd00db00db00db00d900d900d900d900d900d900d700d700d700d700d700d600d700d700d700d700d700d700d800d900d900d900d500d100d100d100d100cd00cd00cd00cd00cd00cc00cd00cd00cd00cd00cb00ca00cb00cb00cb00cc00cd00cd00cd00cd00cd00cb00cc00cd00cd00cd00cd00cd00cb00cb00ca00cb00cb00cc00cd00cd00cd00ce00cf00cb00cc00cd00cd00cd00cb00cb00cb00c900c900c900c700c700c700c500c500c500c500c500c500c400c500c500c500c600c700c700c700c700c700c600c700c700c700c800c900c900c500c500c500c500c500c600c700c700c700c800c900ca00cb00cc00cd00ce00cf00cf00ce00cf00ce00cf00d000d100d000d100ce00cf00cc00cd00cc00cd00cc00cd00ce00cf00ce00cf00cc00cd00ce00cf00d000d100ce00cf00ce00cf00d000d100d000d100d000d100d000d100d200d300d200d300d200d30069006700670067006700670065006600670067006700670067006700650065005f005f005f0060006100610061005b005b005900590059005900590059005900590059005900590059005700570057005700570057005700570057005700570055005500530053004d004e004f004f004f00500051004f004f004f004f004f004f004f004f004f004d004d004e004f005000510051005100510051005100510052005300530053005100510051005100510051005100520053004f004f005000510051004f00500051004f005000510051005100500051005100510052005300510051005200530052005300530054005500550055005400550053005300530051005100510051005200530053005300530051005100510051004c004d004e004f004e004f004f004f004f004f004f00500051004f004f004f004d004e004f004f0050005100510051005100510051005100510052005300540055005100520053005300530053005300540055005500550056005700570057005600570055005600570057005700570057005800590059005900590057002e002f002f002d002d002b002b002b002b002700270028002900270027002700270028002900290029002900270028002900290029002700280029002a002b002c002d002e002f002b002b002b002b002c002d002d002d002d002b002c002d002d002e002f002f002f002f002b002b002b002b002c002d002d002d002d002d0029002a002b002b002b002b002b002b002b002b002b002b002b002900290029002a002b0029002900290029002700280029002a002b002b002900290027002700110011000f000f000f001000110011001100110011000f001000110011001100110011000f000d000d000d000d000e000f000d000b000b000b000b000c000d00050003000300030004000500050005000500060007000800090009000a000b000500050005000500050005000500050006000700050005000300030003000100010001000000000000000000000000000000010000000000000000000000000000000100020003000000000000000000000001000200030001000200030001000100010000000000010000000000000000000000010002000300010001000100000000000000000000000000010000000000000000000000000000000000010000000000000001000000000000000000010000000000000001000000000000000000010000000000000000000000000000000000010002000300010000000000000000000000010002000300010000000000000000000000010000000000000000000000000000000000010002000300000000000000000000000100020003000000000000000000000000000000010000000000000000000000000001000200030001000000000000000000000000000000010000000000000000000000000000000000010000000000000000000100000000000000010002000300010001000100000000000000010000000000000000000000000000000000010002000300010001000100000000000000010002000300010000000000010002000300030003000100000000000000000000000000010002000300000000000100020003000400050006000700070007000700070006000700080009000100010001000000000000000100020003000000000000000000000000000000010000000000000000000000000000000000010000000000000000000000010002000300020003000300030003000000000000000000010000000000000000000000000000000000010002000300040005000100020003000300030001000100000000000000000000000000010000000000000000000000000000000000010002000300010002000300010002000300030003000300000000000000000000000000010002000300010001000100000000000000010002000300000000000000000000000000010000000000000000000000000000000000010000000000000000000000000001000200030004000500030000000000010000000000010000000000000000000000000000000000010000000000000000000100000000000000010000000000000000000000000000000000010002000300010000000000000000000000010002000300020003000300030004000500050002000300010001000000000000000000010000000000000000000000000000000000010002000300040005000100020003000300030001000100000000000000000000000000010000000000000000000100020003000400050003000300030000000000000000000000010000000000000000000000000000000000010000000000000000

def aCode : ℕ := 0x13880ddf0dde0ddf0dde0dde0ddd0dde0ddd0ddc0ddb0ddc0ddb0dda0dd90dda0dd90dd80dd70dd80dd70dd60dd50dd60dd50dd50dd40dd50dd40dd30dd20dd30dd20dd10dd00dd10dd00dcf0dce0dcf0dce0dcd0dcc0dcd0dcc0dcc0dcb0dcc0dcb0dca0dc90dca0dc90dc80dc70dc80dc70dc60dc50dc60dc50dc40dc30dc40dc30dc30dc20dc30dc20dc10dc00dc10dc00dbf0dbe0dbf0dbe0dbd0dbc0dbd0dbc0dbb0dba0dbb0dba0dba0db90dba0db90db80db70db80db70db60db50db60db50db40db30db40db30db20db10db20db10db10db00db10db00daf0dae0daf0dae0dad0dac0dad0dac0dab0daa0dab0daa0da90da80da90da80da80da70da80da70da60da50da60da50da40da30da40da30da20da10da20da10da00d9f0da00d9f0d9f0d9e0d9f0d9e0d9d0d9c0d9d0d9c0d9b0d9a0d9b0d9a0d990d980d990d980d970d960d970d960d960d950d960d950d940d930d940d930d920d910d920d910d900d8f0d900d8f0d8e0d8d0d8e0d8d0d8d0d8c0d8d0d8c0d8b0d8a0d8b0d8a0d890d880d890d880d870d860d870d860d850d840d850d840d840d830d840d830d820d810d820d810d800d7f0d800d7f0d7e0d7d0d7e0d7d0d7c0d7b0d7c0d7b0d7b0d7a0d7b0d7a0d790d780d790d780d770d760d770d760d750d740d750d740d730d720d730d720d720d710d720d710d700d6f0d700d6f0d6e0d6d0d6e0d6d0d6c0d6b0d6c0d6b0d6a0d690d6a0d690d690d680d690d680d670d660d670d660d650d640d650d640d630d620d630d620d610d600d610d600d600d5f0d600d5f0d5e0d5d0d5e0d5d0d5c0d5b0d5c0d5b0d5a0d590d5a0d590d580d570d580d570d570d560d570d560d550d540d550d540d530d520d530d520d510d500d510d500d4f0d4e0d4f0d4e0d4e0d4d0d4e0d4d0d4c0d4b0d4c0d4b0d4a0d490d4a0d490d480d470d480d470d460d450d460d450d450d440d450d440d430d420d430d420d410d400d410d400d3f0d3e0d3f0d3e0d3d0d3c0d3d0d3c0d3c0d3b0d3c0d3b0d3a0d390d3a0d390d380d370d380d370d360d350d360d350d340d330d340d330d330d320d330d320d310d300d310d300d2f0d2e0d2f0d2e0d2d0d2c0d2d0d2c0d2b0d2a0d2b0d2a0d2a0d290d2a0d290d280d270d280d270d260d250d260d250d240d230d240d230d220d210d220d210d210d200d210d200d1f0d1e0d1f0d1e0d1d0d1c0d1d0d1c0d1b0d1a0d1b0d1a0d190d180d190d180d180d170d180d170d160d150d160d150d140d130d140d130d120d110d120d110d100d0f0d100d0f0d0f0d0e0d0f0d0e0d0d0d0c0d0d0d0c0d0b0d0a0d0b0d0a0d090d080d090d080d070d060d070d060d060d050d060d050d040d030d040d030d020d010d020d010d000cff0d000cff0cfe0cfd0cfe0cfd0cfd0cfc0cfd0cfc0cfb0cfa0cfb0cfa0cf90cf80cf90cf80cf70cf60cf70cf60cf50cf40cf50cf40cf40cf30cf40cf30cf20cf10cf20cf10cf00cef0cf00cef0cee0ced0cee0ced0cec0ceb0cec0ceb0ceb0cea0ceb0cea0ce90ce80ce90ce80ce70ce60ce70ce60ce50ce40ce50ce40ce30ce20ce30ce20ce20ce10ce20ce10ce00cdf0ce00cdf0cde0cdd0cde0cdd0cdc0cdb0cdc0cdb0cda0cd90cda0cd90cd90cd80cd90cd80cd70cd60cd70cd60cd50cd40cd50cd40cd30cd20cd30cd20cd10cd00cd10cd00cd00ccf0cd00ccf0cce0ccd0cce0ccd0ccc0ccb0ccc0ccb0cca0cc90cca0cc90cc80cc70cc80cc70cc70cc60cc70cc60cc50cc40cc50cc40cc30cc20cc30cc20cc10cc00cc10cc00cbf0cbe0cbf0cbe0cbe0cbd0cbe0cbd0cbc0cbb0cbc0cbb0cba0cb90cba0cb90cb80cb70cb80cb70cb60cb50cb60cb50cb50cb40cb50cb40cb30cb20cb30cb20cb10cb00cb10cb00caf0cae0caf0cae0cad0cac0cad0cac0cac0cab0cac0cab0caa0ca90caa0ca90ca80ca70ca80ca70ca60ca50ca60ca50ca40ca30ca40ca30ca30ca20ca30ca20ca10ca00ca10ca00c9f0c9e0c9f0c9e0c9d0c9c0c9d0c9c0c9b0c9a0c9b0c9a0c9a0c990c9a0c990c980c970c980c970c960c950c960c950c940c930c940c930c920c910c920c910c910c900c910c900c8f0c8e0c8f0c8e0c8d0c8c0c8d0c8c0c8b0c8a0c8b0c8a0c890c880c890c880c880c870c880c870c860c850c860c850c840c830c840c830c820c810c820c810c800c7f0c800c7f0c7f0c7e0c7f0c7e0c7d0c7c0c7d0c7c0c7b0c7a0c7b0c7a0c790c780c790c780c770c760c770c760c760c750c760c750c740c730c740c730c720c710c720c710c700c6f0c700c6f0c6e0c6d0c6e0c6d0c6d0c6c0c6d0c6c0c6b0c6a0c6b0c6a0c690c680c690c680c670c660c670c660c650c640c650c640c640c630c640c630c620c610c620c610c600c5f0c600c5f0c5e0c5d0c5e0c5d0c5c0c5b0c5c0c5b0c5b0c5a0c5b0c5a0c590c580c590c580c570c560c570c560c550c540c550c540c530c520c530c520c520c510c520c510c500c4f0c500c4f0c4e0c4d0c4e0c4d0c4c0c4b0c4c0c4b0c4a0c490c4a0c490c490c480c490c480c470c460c470c460c450c440c450c440c430c420c430c420c410c400c410c400c400c3f0c400c3f0c3e0c3d0c3e0c3d0c3c0c3b0c3c0c3b0c3a0c390c3a0c390c380c370c380c370c370c360c370c360c350c340c350c340c330c320c330c320c310c300c310c300c2f0c2e0c2f0c2e0c2e0c2d0c2e0c2d0c2c0c2b0c2c0c2b0c2a0c290c2a0c290c280c270c280c270c260c250c260c250c250c240c250c240c230c220c230c220c210c200c210c200c1f0c1e0c1f0c1e0c1d0c1c0c1d0c1c0c1c0c1b0c1c0c1b0c1a0c190c1a0c190c180c170c180c170c160c150c160c150c140c130c140c130c130c120c130c120c110c100c110c100c0f0c0e0c0f0c0e0c0d0c0c0c0d0c0c0c0b0c0a0c0b0c0a0c0a0c090c0a0c090c080c070c080c070c060c050c060c050c040c030c040c030c020c010c020c010c010c000c010c000bff0bfe0bff0bfe0bfd0bfc0bfd0bfc0bfb0bfa0bfb0bfa0bf90bf80bf90bf80bf80bf70bf80bf70bf60bf50bf60bf50bf40bf30bf40bf30bf20bf10bf20bf10bf00bef0bf00bef0bef0bee0bef0bee0bed0bec0bed0bec0beb0bea0beb0bea0be90be80be90be80be70be60be70be60be60be50be60be50be40be30be40be30be20be10be20be10be00bdf0be00bdf0bde0bdd0bde0bdd0bdd0bdc0bdd0bdc0bdb0bda0bdb0bda0bd90bd80bd90bd80bd70bd60bd70bd60bd50bd40bd50bd40bd40bd30bd40bd30bd20bd10bd20bd10bd00bcf0bd00bcf0bce0bcd0bce0bcd0bcc0bcb0bcc0bcb0bcb0bca0bcb0bca0bc90bc80bc90bc80bc70bc60bc70bc60bc50bc40bc50bc40bc30bc20bc30bc20bc20bc10bc20bc10bc00bbf0bc00bbf0bbe0bbd0bbe0bbd0bbc0bbb0bbc0bbb0bba0bb90bba0bb90bb90bb80bb90bb80bb70bb60bb70bb60bb50bb40bb50bb40bb30bb20bb30bb20bb10bb00bb10bb00bb00baf0bb00baf0bae0bad0bae0bad0bac0bab0bac0bab0baa0ba90baa0ba90ba80ba70ba80ba70ba70ba60ba70ba60ba50ba40ba50ba40ba30ba20ba30ba20ba10ba00ba10ba00b9f0b9e0b9f0b9e0b9e0b9d0b9e0b9d0b9c0b9b0b9c0b9b0b9a0b990b9a0b990b980b970b980b970b960b950b960b950b950b940b950b940b930b920b930b920b910b900b910b900b8f0b8e0b8f0b8e0b8d0b8c0b8d0b8c0b8c0b8b0b8c0b8b0b8a0b890b8a0b890b880b870b880b870b860b850b860b850b840b830b840b830b830b820b830b820b810b800b810b800b7f0b7e0b7f0b7e0b7d0b7c0b7d0b7c0b7b0b7a0b7b0b7a0b7a0b790b7a0b790b780b770b780b770b760b750b760b750b740b730b740b730b720b710b720b710b710b700b710b700b6f0b6e0b6f0b6e0b6d0b6c0b6d0b6c0b6b0b6a0b6b0b6a0b690b680b690b680b680b670b680b670b660b650b660b650b640b630b640b630b620b610b620b610b600b5f0b600b5f0b5f0b5e0b5f0b5e0b5d0b5c0b5d0b5c0b5b0b5a0b5b0b5a0b590b580b590b580b570b560b570b560b560b550b560b550b540b530b540b530b520b510b520b510b500b4f0b500b4f0b4e0b4d0b4e0b4d0b4d0b4c0b4d0b4c0b4b0b4a0b4b0b4a0b490b480b490b480b470b460b470b460b450b440b450b440b440b430b440b430b420b410b420b410b400b3f0b400b3f0b3e0b3d0b3e0b3d0b3c0b3b0b3c0b3b0b3b0b3a0b3b0b3a0b390b380b390b380b370b360b370b360b350b340b350b340b330b320b330b320b320b310b320b310b300b2f0b300b2f0b2e0b2d0b2e0b2d0b2c0b2b0b2c0b2b0b2a0b290b2a0b290b290b280b290b280b270b260b270b260b250b240b250b240b230b220b230b220b210b200b210b200b200b1f0b200b1f0b1e0b1d0b1e0b1d0b1c0b1b0b1c0b1b0b1a0b190b1a0b190b180b170b180b170b170b160b170b160b150b140b150b140b130b120b130b120b110b100b110b100b0f0b0e0b0f0b0e0b0e0b0d0b0e0b0d0b0c0b0b0b0c0b0b0b0a0b090b0a0b090b080b070b080b070b060b050b060b050b050b040b050b040b030b020b030b020b010b000b010b000aff0afe0aff0afe0afd0afc0afd0afc0afc0afb0afc0afb0afa0af90afa0af90af80af70af80af70af60af50af60af50af40af30af40af30af30af20af30af20af10af00af10af00aef0aee0aef0aee0aed0aec0aed0aec0aeb0aea0aeb0aea0aea0ae90aea0ae90ae80ae70ae80ae70ae60ae50ae60ae50ae40ae30ae40ae30ae20ae10ae20ae10ae10ae00ae10ae00adf0ade0adf0ade0add0adc0add0adc0adb0ada0adb0ada0ad90ad80ad90ad80ad80ad70ad80ad70ad60ad50ad60ad50ad40ad30ad40ad30ad20ad10ad20ad10ad00acf0ad00acf0acf0ace0acf0ace0acd0acc0acd0acc0acb0aca0acb0aca0ac90ac80ac90ac80ac70ac60ac70ac60ac60ac50ac60ac50ac40ac30ac40ac30ac20ac10ac20ac10ac00abf0ac00abf0abe0abd0abe0abd0abd0abc0abd0abc0abb0aba0abb0aba0ab90ab80ab90ab80ab70ab60ab70ab60ab50ab40ab50ab40ab40ab30ab40ab30ab20ab10ab20ab10ab00aaf0ab00aaf0aae0aad0aae0aad0aac0aab0aac0aab0aab0aaa0aab0aaa0aa90aa80aa90aa80aa70aa60aa70aa60aa50aa40aa50aa40aa30aa20aa30aa20aa20aa10aa20aa10aa00a9f0aa00a9f0a9e0a9d0a9e0a9d0a9c0a9b0a9c0a9b0a9a0a990a9a0a990a990a980a990a980a970a960a970a960a950a940a950a940a930a920a930a920a910a900a910a900a900a8f0a900a8f0a8e0a8d0a8e0a8d0a8c0a8b0a8c0a8b0a8a0a890a8a0a890a880a870a880a870a870a860a870a860a850a840a850a840a830a820a830a820a810a800a810a800a7f0a7e0a7f0a7e0a7e0a7d0a7e0a7d0a7c0a7b0a7c0a7b0a7a0a790a7a0a790a780a770a780a770a760a750a760a750a750a740a750a740a730a720a730a720a710a700a710a700a6f0a6e0a6f0a6e0a6d0a6c0a6d0a6c0a6c0a6b0a6c0a6b0a6a0a690a6a0a690a680a670a680a670a660a650a660a650a640a630a640a630a630a620a630a620a610a600a610a600a5f0a5e0a5f0a5e0a5d0a5c0a5d0a5c0a5b0a5a0a5b0a5a0a5a0a590a5a0a590a580a570a580a570a560a550a560a550a540a530a540a530a520a510a520a510a510a500a510a500a4f0a4e0a4f0a4e0a4d0a4c0a4d0a4c0a4b0a4a0a4b0a4a0a490a480a490a480a480a470a480a470a460a450a460a450a440a430a440a430a420a410a420a410a400a3f0a400a3f0a3f0a3e0a3f0a3e0a3d0a3c0a3d0a3c0a3b0a3a0a3b0a3a0a390a380a390a380a370a360a370a360a360a350a360a350a340a330a340a330a320a310a320a310a300a2f0a300a2f0a2e0a2d0a2e0a2d0a2d0a2c0a2d0a2c0a2b0a2a0a2b0a2a0a290a280a290a280a270a260a270a260a250a240a250a240a240a230a240a230a220a210a220a210a200a1f0a200a1f0a1e0a1d0a1e0a1d0a1c0a1b0a1c0a1b0a1b0a1a0a1b0a1a0a190a180a190a180a170a160a170a160a150a140a150a140a130a120a130a120a120a110a120a110a100a0f0a100a0f0a0e0a0d0a0e0a0d0a0c0a0b0a0c0a0b0a0a0a090a0a0a090a090a080a090a080a070a060a070a060a050a040a050a040a030a020a030a020a010a000a010a000a0009ff0a0009ff09fe09fd09fe09fd09fc09fb09fc09fb09fa09f909fa09f909f809f709f809f709f709f609f709f609f509f409f509f409f309f209f309f209f109f009f109f009ef09ee09ef09ee09ee09ed09ee09ed09ec09eb09ec09eb09ea09e909ea09e909e809e709e809e709e609e509e609e509e509e409e509e409e309e209e309e209e109e009e109e009df09de09df09de09dd09dc09dd09dc09dc09db09dc09db09da09d909da09d909d809d709d809d709d609d509d609d509d409d309d409d309d309d209d309d209d109d009d109d009cf09ce09cf09ce09cd09cc09cd09cc09cb09ca09cb09ca09ca09c909ca09c909c809c709c809c709c609c509c609c509c409c309c409c309c209c109c209c109c109c009c109c009bf09be09bf09be09bd09bc09bd09bc09bb09ba09bb09ba09b909b809b909b809b809b709b809b709b609b509b609b509b409b309b409b309b209b109b209b109b009af09b009af09af09ae09af09ae09ad09ac09ad09ac09ab09aa09ab09aa09a909a809a909a809a709a609a709a609a609a509a609a509a409a309a409a309a209a109a209a109a0099f09a0099f099e099d099e099d099d099c099d099c099b099a099b099a099909980999099809970996099709960995099409950994099409930994099309920991099209910990098f0990098f098e098d098e098d098c098b098c098b098b098a098b098a098909880989098809870986098709860985098409850984098309820983098209820981098209810980097f0980097f097e097d097e097d097c097b097c097b097a0979097a0979097909780979097809770976097709760975097409750974097309720973097209710970097109700970096f0970096f096e096d096e096d096c096b096c096b096a0969096a096909680967096809670967096609670966096509640965096409630962096309620961096009610960095f095e095f095e095e095d095e095d095c095b095c095b095a0959095a095909580957095809570956095509560955095509540955095409530952095309520951095009510950094f094e094f094e094d094c094d094c094c094b094c094b094a0949094a094909480947094809470946094509460945094409430944094309430942094309420941094009410940093f093e093f093e093d093c093d093c093b093a093b093a093a0939093a093909380937093809370936093509360935093409330934093309320931093209310931093009310930092f092e092f092e092d092c092d092c092b092a092b092a092909280929092809280927092809270926092509260925092409230924092309220921092209210920091f0920091f091f091e091f091e091d091c091d091c091b091a091b091a091909180919091809170916091709160916091509160915091409130914091309120911091209110910090f0910090f090e090d090e090d090d090c090d090c090b090a090b090a09090908090909080907090609070906090509040905090409040903090409030902090109020901090008ff090008ff08fe08fd08fe08fd08fc08fb08fc08fb08fb08fa08fb08fa08f908f808f908f808f708f608f708f608f508f408f508f408f308f208f308f208f208f108f208f108f008ef08f008ef08ee08ed08ee08ed08ec08eb08ec08eb08ea08e908ea08e908e908e808e908e808e708e608e708e608e508e408e508e408e308e208e308e208e108e008e108e008e008df08e008df08de08dd08de08dd08dc08db08dc08db08da08d908da08d908d808d708d808d708d708d608d708d608d508d408d508d408d308d208d308d208d108d008d108d008cf08ce08cf08ce08ce08cd08ce08cd08cc08cb08cc08cb08ca08c908ca08c908c808c708c808c708c608c508c608c508c508c408c508c408c308c208c308c208c108c008c108c008bf08be08bf08be08bd08bc08bd08bc08bc08bb08bc08bb08ba08b908ba08b908b808b708b808b708b608b508b608b508b408b308b408b308b308b208b308b208b108b008b108b008af08ae08af08ae08ad08ac08ad08ac08ab08aa08ab08aa08aa08a908aa08a908a808a708a808a708a608a508a608a508a408a308a408a308a208a108a208a108a108a008a108a0089f089e089f089e089d089c089d089c089b089a089b089a089908980899089808980897089808970896089508960895089408930894089308920891089208910890088f0890088f088f088e088f088e088d088c088d088c088b088a088b088a088908880889088808870886088708860886088508860885088408830884088308820881088208810880087f0880087f087e087d087e087d087d087c087d087c087b087a087b087a087908780879087808770876087708760875087408750874087408730874087308720871087208710870086f0870086f086e086d086e086d086c086b086c086b086b086a086b086a086908680869086808670866086708660865086408650864086308620863086208620861086208610860085f0860085f085e085d085e085d085c085b085c085b085a0859085a0859085908580859085808570856085708560855085408550854085308520853085208510850085108500850084f0850084f084e084d084e084d084c084b084c084b084a0849084a084908480847084808470847084608470846084508440845084408430842084308420841084008410840083f083e083f083e083e083d083e083d083c083b083c083b083a0839083a083908380837083808370836083508360835083508340835083408330832083308320831083008310830082f082e082f082e082d082c082d082c082c082b082c082b082a0829082a082908280827082808270826082508260825082408230824082308230822082308220821082008210820081f081e081f081e081d081c081d081c081b081a081b081a081a0819081a081908180817081808170816081508160815081408130814081308120811081208110811081008110810080f080e080f080e080d080c080d080c080b080a080b080a08090808080908080808080708080807080608050806080508040803080408030802080108020801080007ff080007ff07ff07fe07ff07fe07fd07fc07fd07fc07fb07fa07fb07fa07f907f807f907f807f707f607f707f607f607f507f607f507f407f307f407f307f207f107f207f107f007ef07f007ef07ee07ed07ee07ed07ed07ec07ed07ec07eb07ea07eb07ea07e907e807e907e807e707e607e707e607e507e407e507e407e407e307e407e307e207e107e207e107e007df07e007df07de07dd07de07dd07dc07db07dc07db07db07da07db07da07d907d807d907d807d707d607d707d607d507d407d507d407d307d207d307d207d207d107d207d107d007cf07d007cf07ce07cd07ce07cd07cc07cb07cc07cb07ca07c907ca07c907c907c807c907c807c707c607c707c607c507c407c507c407c307c207c307c207c107c007c107c007c007bf07c007bf07be07bd07be07bd07bc07bb07bc07bb07ba07b907ba07b907b807b707b807b707b707b607b707b607b507b407b507b407b307b207b307b207b107b007b107b007af07ae07af07ae07ae07ad07ae07ad07ac07ab07ac07ab07aa07a907aa07a907a807a707a807a707a607a507a607a507a507a407a507a407a307a207a307a207a107a007a107a0079f079e079f079e079d079c079d079c079c079b079c079b079a0799079a079907980797079807970796079507960795079407930794079307930792079307920791079007910790078f078e078f078e078d078c078d078c078b078a078b078a078a0789078a078907880787078807870786078507860785078407830784078307820781078207810781078007810780077f077e077f077e077d077c077d077c077b077a077b077a077907780779077807780777077807770776077507760775077407730774077307720771077207710770076f0770076f076f076e076f076e076d076c076d076c076b076a076b076a076907680769076807670766076707660766076507660765076407630764076307620761076207610760075f0760075f075e075d075e075d075d075c075d075c075b075a075b075a075907580759075807570756075707560755075407550754075407530754075307520751075207510750074f0750074f074e074d074e074d074c074b074c074b074b074a074b074a074907480749074807470746074707460745074407450744074307420743074207420741074207410740073f0740073f073e073d073e073d073c073b073c073b073a0739073a0739073907380739073807370736073707360735073407350734073307320733073207310730073107300730072f0730072f072e072d072e072d072c072b072c072b072a0729072a072907280727072807270727072607270726072507240725072407230722072307220721072007210720071f071e071f071e071e071d071e071d071c071b071c071b071a0719071a071907180717071807170716071507160715071507140715071407130712071307120711071007110710070f070e070f070e070d070c070d070c070c070b070c070b070a0709070a07090708070707080707070607050706070507040703070407030703070207030702070107000701070006ff06fe06ff06fe06fd06fc06fd06fc06fb06fa06fb06fa06fa06f906fa06f906f806f706f806f706f606f506f606f506f406f306f406f306f206f106f206f106f106f006f106f006ef06ee06ef06ee06ed06ec06ed06ec06eb06ea06eb06ea06e906e806e906e806e806e706e806e706e606e506e606e506e406e306e406e306e206e106e206e106e006df06e006df06df06de06df06de06dd06dc06dd06dc06db06da06db06da06d906d806d906d806d706a606d706a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606cf06a606c706a606c706a606c106a606c106a606c106a606c106a606bf06a606bf06a606bd06a606bd06a606b906a606b906a606b906a606b906a606b906a606b906a606b906a606b906a606b706a606b706a606b506a606b506a606b506a606b506a606b506a606b506a606b306a606b306a606b306a606b306a606af06a606af06a606ad06a606ad06a606ab06a606ab06a606ab06a606ab06a606ab06a606ab06a606a706a606a706a606a506a606a506a606a506a606a506a606a506a606a506a606a506a606a506a606a506a606a506a606a506a406a506a406a306a206a306a206a1069e06a1069e069d069c069d069c069b0698069b0698069506940695069406930692069306920691069006910690068f0690068f0690068f068c068f068c068d068c068d068c068b068a068b068a068b068a068b068a068b068a068b068a0689068a0689068a0689068806890688068706860687068606830682068306820681068006810680067f0680067f0680067f0680067f0680067f067c067f067c067b067c067b067c067b067a067b067a067906780679067806770676067706760677067606770676067506740675067406710670067106700671067006710670066f0670066f0670066f066e066f066e066d066c066d066c066b0666066b066606670666066706660663066206630662065f0660065f0660065f065e065f065e065d065c065d065c065b065c065b065c065b065a065b065a065b065a065b065a065b065a065b065a065b065a065b065a0659065606590656065506560655065606550654065506540653065206530652065106500651065006510650065106500651065006510650064d064a064d064a0649064806490648064706420647064206410642064106420641064006410640063f063e063f063e063b063a063b063a06390636063906360637063606370636062f062e062f062e062d062e062d062e062d062c062d062c06290628062906280627062606270626062706260627062606270626062706260627062606270626062706260627062606250624062506240623062006230620061f0620061f0620061f061e061f061e061d061c061d061c061b0616061b0616061506140615061406130612061306120611060e0611060e060f060e060f060e060d060c060d060c060b060a060b060a0609060a0609060a06090608060906080605060406050604060306020603060205ff05fc05ff05fc05fd05fc05fd05fc05fb05fa05fb05fa05f905f805f905f805f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f705f605f305f205f305f205f305f205f305f205f105f005f105f005f105f005f105f005f105f005f105f005f105f005f105f005ef05ee05ef05ee05ed05ea05ed05ea05e905ea05e905ea05e905ea05e905ea05e905e605e905e605e705e605e705e605e705e605e705e605e505e605e505e605e505e405e505e405e105e005e105e005df05e005df05e005df05de05df05de05dd05dc05dd05dc05db05d805db05d805d705d405d705d405d305d205d305d205d305d205d305d205d305d205d305d205cf05cc05cf05cc05cb05ca05cb05ca05cb05ca05cb05ca05c905c605c905c605c505c405c505c405c305c205c305c205c105c005c105c005c105c005c105c005bd05bc05bd05bc05bb05ba05bb05ba05bb05ba05bb05ba05bb05ba05bb05ba05bb05ba05bb05ba05b905ba05b905ba05b905ba05b905ba05b905b805b905b805b705b805b705b805b705b405b705b405b305b205b305b205b105b005b105b005af05ae05af05ae05af05ae05af05ae05af05ae05af05ae05ab05aa05ab05aa05a905a805a905a805a905a805a905a805a905a805a905a805a705a605a705a605a1059e05a1059e059705960597059605950594059505940593059005930590058f058e058f058e058d058c058d058c058b058a058b058a058b058a058b058a058b058a058b058a058b058a058b058a058b058a058b058a058b058a058b058a058705860587058605850582058505820581057e0581057e057d057a057d057a057b057a057b057a057905780579057805750572057505720571057005710570056b056a056b056a05690568056905680567056805670568056705660567056605630562056305620561056005610560055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055f055e055d055a055d055a0559055805590558055705560557055605550554055505540555055405550554054f054e054f054e054f054e054f054e054d054c054d054c054b054c054b054c054b054c054b054c054b0548054b05480547054605470546054505440545054405450544054505440541053e0541053e053d053c053d053c053b053a053b053a053b053a053b053a053505340535053405330532053305320531053005310530052d052c052d052c052b052c052b052c052b0528052b0528052705240527052405230522052305220521051e0521051e051b051a051b051a051b051a051b051a051905180519051805170518051705180517051805170518051705160517051605150516051505160515051205150512051505120515051205150512051505120515051205150512050f0510050f0510050f050e050f050e050d050c050d050c0509050805090508050505040505050405030504050305040503050005030500050105000501050004ff04fe04ff04fe04fd04fc04fd04fc04fb04fa04fb04fa04fb04fa04fb04fa04f704f404f704f404f504f404f504f404f104e804f104e804e504e604e504e604e504e404e504e404e304e204e304e204e304e204e304e204df04dc04df04dc04db04da04db04da04d904d804d904d804d704d804d704d804d704d804d704d804d704d804d704d804d704d604d704d604d304d204d304d204d104d004d104d004cf04d004cf04d004cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cd04ca04cd04ca04cb04ca04cb04ca04c904c804c904c804c704c604c704c604c504c404c504c404c504c404c504c404c104c004c104c004bf04be04bf04be04bd04be04bd04be04bd04ba04bd04ba04b904b804b904b804b704b604b704b604b504b404b504b404b304b204b304b204b304b204b304b204ad04ac04ad04ac04ab04aa04ab04aa04a904aa04a904aa04a904a604a904a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a704a604a504a604a504a604a504a404a504a404a104a004a104a004a104a004a104a004a104a004a104a0049d049c049d049c049b049a049b049a04990498049904980497049804970498049704940497049404950494049504940495049404950494049504940495049404950494049504940493049404930494049304940493049404930492049304920491049004910490048f048e048f048e048f048e048f048e048f048e048f048e048b048c048b048c048b0488048b0488048704860487048604850482048504820483048204830482048104820481048204810482048104820481048004810480047d0478047d0478047704760477047604750474047504740473046e0473046e046f046e046f046e046d046e046d046e046d046e046d046e046d046e046d046e046d046c046d046c046b046a046b046a0467046604670466046704660467046604670466046704660465046604650466046504640465046404630462046304620461045e0461045e045d045e045d045e045d045c045d045c045b045a045b045a04590454045904540453045404530454045304520453045204530452045304520451044e0451044e044b044c044b044c044b0448044b0448044704480447044804470446044704460447044604470446044304420443044204430442044304420441044004410440043d043a043d043a043b043a043b043a043904380439043804390438043904380437043604370436043504340435043404310430043104300431043004310430042f042e042f042e042d042c042d042c042b0428042b04280427042804270428042704240427042404230424042304240423042204230422041f041e041f041e041f041e041f041e041b041a041b041a041b041a041b041a04190416041904160415041604150416041504140415041404130412041304120411041004110410040d040a040d040a040b040a040b040a0409040804090408040904080409040804070404040704040401040204010402040104000401040003ff040003ff040003ff03fe03ff03fe03fb03fa03fb03fa03fb03fa03fb03fa03f903f803f903f803f703f603f703f603f503f003f503f003ef03f003ef03f003ef03ee03ef03ee03ef03ee03ef03ee03ed03e803ed03e803e703e803e703e803e703e603e703e603e703e603e703e603e503e403e503e403e303e003e303e003df03e003df03e003df03de03df03de03dd03dc03dd03dc03d903d603d903d603d703d603d703d603d503d403d503d403d503d403d503d403d303d203d303d203d103ce03d103ce03cd03ce03cd03ce03cd03cc03cd03cc03cb03ca03cb03ca03c903c803c903c803c503c403c503c403c503c403c503c403c303c003c303c003bf03c003bf03c003bf03bc03bf03bc03b903ba03b903ba03b903b803b903b803b703b803b703b803b703b603b703b603b303b203b303b203b303b203b303b203b103b003b103b003af03ae03af03ae03ad03aa03ad03aa03a703a803a703a803a703a603a703a603a503a603a503a603a503a403a503a403a1039e03a1039e039f039e039f039e039d039a039d039a039903980399039803970396039703960395039403950394039503940395039403950394039503940393039203930392038d038c038d038c038d038c038d038c038703840387038403830382038303820381038003810380037d037c037d037c037b037a037b037a0379037a0379037a0379037a0379037a0379037a0379037a0379037a0379037a0379037a0379037a03790378037903780373037203730372037303720373037203710372037103720371037003710370036f036e036f036e036b036a036b036a036b036a036b036a03690368036903680367036603670366036503620365036203610362036103620361036003610360035f035c035f035c035903580359035803570356035703560355035403550354035303540353035403530354035303540353035003530350034f0350034f0350034f034e034f034e034d034c034d034c034b034a034b034a034503420345034203430342034303420341033e0341033e033d033e033d033e033d033e033d033e033d033c033d033c033b033c033b033c033b033a033b033a03390338033903380335033403350334033503340335033403330332033303320331033003310330032f032c032f032c0329032a0329032a03290326032903260323032403230324032303220323032203230322032303220321032003210320031f0320031f0320031f031e031f031e031d031a031d031a0317031803170318031703160317031603150316031503160315031403150314030f030e030f030e030f030e030f030e030d030e030d030e030d030c030d030c030b0308030b0308030703080307030803070306030703060305030403050304030303020303030202ff02fe02ff02fe02ff02fe02ff02fe02fd02fc02fd02fc02fb02f802fb02f802f302f402f302f402f302f202f302f202f102f002f102f002ed02f002ed02f002ed02f002ed02f002ed02ec02ed02ec02ed02ec02ed02ec02eb02ea02eb02ea02e902e802e902e802e702e402e702e402e302e402e302e402e302e202e302e202df02de02df02de02df02de02df02de02db02da02db02da02db02da02db02da02d902d802d902d802d702d602d702d602d502d202d502d202cf02d002cf02d002cf02ce02cf02ce02cd02ce02cd02ce02cd02cc02cd02cc02c902c602c902c602c502c402c502c402c302c002c302c002bf02be02bf02be02bf02be02bf02be02bd02bc02bd02bc02bd02bc02bd02bc02bd02bc02bd02bc02bb02ba02bb02ba02b702b602b702b602b702b602b702b602b502b402b502b402b302b202b302b202b102ac02b102ac02a902aa02a902aa02a902a802a902a802a502a402a502a402a502a402a502a402a502a402a502a402a302a202a302a202a302a202a302a202a102a002a102a0029f029c029f029c029b029c029b029c029b029a029b029a029702920297029202930292029302920291029002910290028f028e028f028e028f028e028f028e028f028e028f028e028d028a028d028a0289028a0289028a02890288028902880287028602870286028502840285028402810280028102800281028002810280027f

def bCode : ℕ := 0x1046104510441045104410431042104310421040103f1040103f103e103d103e103a103c103a103910381039103810371036103710361034103310341033103210311032102e1030102e102d102c102d102c102b102a102b102a10281027102810271026102510261022102410221021102010211020101f101e101f101e101c101b101c101b101a1019101a101610181016101510141015101410131012101310121010100f1010100f100e100d100e100a100c100a1009100810091008100710061007100610041003100410031002100110020ffe10000ffe0ffd0ffc0ffd0ffc0ffb0ffa0ffb0ffa0ff80ff70ff80ff70ff60ff50ff60ff20ff40ff20ff10ff00ff10ff00fef0fee0fef0fee0fec0feb0fec0feb0fea0fe90fea0fe60fe80fe60fe50fe40fe50fe40fe30fe20fe30fe20fe00fdf0fe00fdf0fde0fdd0fde0fda0fdc0fda0fd90fd80fd90fd80fd70fd60fd70fd60fd40fd30fd40fd30fd20fd10fd20fce0fd00fce0fcd0fcc0fcd0fcc0fcb0fca0fcb0fca0fc80fc70fc80fc70fc60fc50fc60fc20fc40fc20fc10fc00fc10fc00fbf0fbe0fbf0fbe0fbc0fbb0fbc0fbb0fba0fb90fba0fb60fb80fb60fb50fb40fb50fb40fb30fb20fb30fb20fb00faf0fb00faf0fae0fad0fae0faa0fac0faa0fa90fa80fa90fa80fa70fa60fa70fa60fa40fa30fa40fa30fa20fa10fa20f9e0fa00f9e0f9d0f9c0f9d0f9c0f9b0f9a0f9b0f9a0f980f970f980f970f960f950f960f920f940f920f910f900f910f900f8f0f8e0f8f0f8e0f8c0f8b0f8c0f8b0f8a0f890f8a0f860f880f860f850f840f850f840f830f820f830f820f800f7f0f800f7f0f7e0f7d0f7e0f7a0f7c0f7a0f790f780f790f780f770f760f770f760f740f730f740f730f720f710f720f6e0f700f6e0f6d0f6c0f6d0f6c0f6b0f6a0f6b0f6a0f680f670f680f670f660f650f660f620f640f620f610f600f610f600f5f0f5e0f5f0f5e0f5c0f5b0f5c0f5b0f5a0f590f5a0f560f580f560f550f540f550f540f530f520f530f520f500f4f0f500f4f0f4e0f4d0f4e0f4a0f4c0f4a0f490f480f490f480f470f460f470f460f440f430f440f430f420f410f420f3e0f400f3e0f3d0f3c0f3d0f3c0f3b0f3a0f3b0f3a0f380f370f380f370f360f350f360f320f340f320f310f300f310f300f2f0f2e0f2f0f2e0f2c0f2b0f2c0f2b0f2a0f290f2a0f260f280f260f250f240f250f240f230f220f230f220f200f1f0f200f1f0f1e0f1d0f1e0f1a0f1c0f1a0f190f180f190f180f170f160f170f160f140f130f140f130f120f110f120f0e0f100f0e0f0d0f0c0f0d0f0c0f0b0f0a0f0b0f0a0f080f070f080f070f060f050f060f020f040f020f010f000f010f000eff0efe0eff0efe0efc0efb0efc0efb0efa0ef90efa0ef60ef80ef60ef50ef40ef50ef40ef30ef20ef30ef20ef00eef0ef00eef0eee0eed0eee0eea0eec0eea0ee90ee80ee90ee80ee70ee60ee70ee60ee40ee30ee40ee30ee20ee10ee20ede0ee00ede0edd0edc0edd0edc0edb0eda0edb0eda0ed80ed70ed80ed70ed60ed50ed60ed20ed40ed20ed10ed00ed10ed00ecf0ece0ecf0ece0ecc0ecb0ecc0ecb0eca0ec90eca0ec60ec80ec60ec50ec40ec50ec40ec30ec20ec30ec20ec00ebf0ec00ebf0ebe0ebd0ebe0eba0ebc0eba0eb90eb80eb90eb80eb70eb60eb70eb60eb40eb30eb40eb30eb20eb10eb20eae0eb00eae0ead0eac0ead0eac0eab0eaa0eab0eaa0ea80ea70ea80ea70ea60ea50ea60ea20ea40ea20ea10ea00ea10ea00e9f0e9e0e9f0e9e0e9c0e9b0e9c0e9b0e9a0e990e9a0e960e980e960e950e940e950e940e930e920e930e920e900e8f0e900e8f0e8e0e8d0e8e0e8a0e8c0e8a0e890e880e890e880e870e860e870e860e840e830e840e830e820e810e820e7e0e800e7e0e7d0e7c0e7d0e7c0e7b0e7a0e7b0e7a0e780e770e780e770e760e750e760e720e740e720e710e700e710e700e6f0e6e0e6f0e6e0e6c0e6b0e6c0e6b0e6a0e690e6a0e660e680e660e650e640e650e640e630e620e630e620e600e5f0e600e5f0e5e0e5d0e5e0e5a0e5c0e5a0e590e580e590e580e570e560e570e560e540e530e540e530e520e510e520e4e0e500e4e0e4d0e4c0e4d0e4c0e4b0e4a0e4b0e4a0e480e470e480e470e460e450e460e420e440e420e410e400e410e400e3f0e3e0e3f0e3e0e3c0e3b0e3c0e3b0e3a0e390e3a0e360e380e360e350e340e350e340e330e320e330e320e300e2f0e300e2f0e2e0e2d0e2e0e2a0e2c0e2a0e290e280e290e280e270e260e270e260e240e230e240e230e220e210e220e1e0e200e1e0e1d0e1c0e1d0e1c0e1b0e1a0e1b0e1a0e180e170e180e170e160e150e160e120e140e120e110e100e110e100e0f0e0e0e0f0e0e0e0c0e0b0e0c0e0b0e0a0e090e0a0e060e080e060e050e040e050e040e030e020e030e020e000dff0e000dff0dfe0dfd0dfe0dfa0dfc0dfa0df90df80df90df80df70df60df70df60df40df30df40df30df20df10df20dee0df00dee0ded0dec0ded0dec0deb0dea0deb0dea0de80de70de80de70de60de50de60de20de40de20de10de00de10de00ddf0dde0ddf0dde0ddc0ddb0ddc0ddb0dda0dd90dda0dd60dd80dd60dd50dd40dd50dd40dd30dd20dd30dd20dd00dcf0dd00dcf0dce0dcd0dce0dca0dcc0dca0dc90dc80dc90dc80dc70dc60dc70dc60dc40dc30dc40dc30dc20dc10dc20dbe0dc00dbe0dbd0dbc0dbd0dbc0dbb0dba0dbb0dba0db80db70db80db70db60db50db60db20db40db20db10db00db10db00daf0dae0daf0dae0dac0dab0dac0dab0daa0da90daa0da60da80da60da50da40da50da40da30da20da30da20da00d9f0da00d9f0d9e0d9d0d9e0d9a0d9c0d9a0d990d980d990d980d970d960d970d960d940d930d940d930d920d910d920d8e0d900d8e0d8d0d8c0d8d0d8c0d8b0d8a0d8b0d8a0d880d870d880d870d860d850d860d820d840d820d810d800d810d800d7f0d7e0d7f0d7e0d7c0d7b0d7c0d7b0d7a0d790d7a0d760d780d760d750d740d750d740d730d720d730d720d700d6f0d700d6f0d6e0d6d0d6e0d6a0d6c0d6a0d690d680d690d680d670d660d670d660d640d630d640d630d620d610d620d5e0d600d5e0d5d0d5c0d5d0d5c0d5b0d5a0d5b0d5a0d580d570d580d570d560d550d560d520d540d520d510d500d510d500d4f0d4e0d4f0d4e0d4c0d4b0d4c0d4b0d4a0d490d4a0d460d480d460d450d440d450d440d430d420d430d420d400d3f0d400d3f0d3e0d3d0d3e0d3a0d3c0d3a0d390d380d390d380d370d360d370d360d340d330d340d330d320d310d320d2e0d300d2e0d2d0d2c0d2d0d2c0d2b0d2a0d2b0d2a0d280d270d280d270d260d250d260d220d240d220d210d200d210d200d1f0d1e0d1f0d1e0d1c0d1b0d1c0d1b0d1a0d190d1a0d160d180d160d150d140d150d140d130d120d130d120d100d0f0d100d0f0d0e0d0d0d0e0d0a0d0c0d0a0d090d080d090d080d070d060d070d060d040d030d040d030d020d010d020cfe0d000cfe0cfd0cfc0cfd0cfc0cfb0cfa0cfb0cfa0cf80cf70cf80cf70cf60cf50cf60cf20cf40cf20cf10cf00cf10cf00cef0cee0cef0cee0cec0ceb0cec0ceb0cea0ce90cea0ce60ce80ce60ce50ce40ce50ce40ce30ce20ce30ce20ce00cdf0ce00cdf0cde0cdd0cde0cda0cdc0cda0cd90cd80cd90cd80cd70cd60cd70cd60cd40cd30cd40cd30cd20cd10cd20cce0cd00cce0ccd0ccc0ccd0ccc0ccb0cca0ccb0cca0cc80cc70cc80cc70cc60cc50cc60cc20cc40cc20cc10cc00cc10cc00cbf0cbe0cbf0cbe0cbc0cbb0cbc0cbb0cba0cb90cba0cb60cb80cb60cb50cb40cb50cb40cb30cb20cb30cb20cb00caf0cb00caf0cae0cad0cae0caa0cac0caa0ca90ca80ca90ca80ca70ca60ca70ca60ca40ca30ca40ca30ca20ca10ca20c9e0ca00c9e0c9d0c9c0c9d0c9c0c9b0c9a0c9b0c9a0c980c970c980c970c960c950c960c920c940c920c910c900c910c900c8f0c8e0c8f0c8e0c8c0c8b0c8c0c8b0c8a0c890c8a0c860c880c860c850c840c850c840c830c820c830c820c800c7f0c800c7f0c7e0c7d0c7e0c7a0c7c0c7a0c790c780c790c780c770c760c770c760c740c730c740c730c720c710c720c6e0c700c6e0c6d0c6c0c6d0c6c0c6b0c6a0c6b0c6a0c680c670c680c670c660c650c660c620c640c620c610c600c610c600c5f0c5e0c5f0c5e0c5c0c5b0c5c0c5b0c5a0c590c5a0c560c580c560c550c540c550c540c530c520c530c520c500c4f0c500c4f0c4e0c4d0c4e0c4a0c4c0c4a0c490c480c490c480c470c460c470c460c440c430c440c430c420c410c420c3e0c400c3e0c3d0c3c0c3d0c3c0c3b0c3a0c3b0c3a0c380c370c380c370c360c350c360c320c340c320c310c300c310c300c2f0c2e0c2f0c2e0c2c0c2b0c2c0c2b0c2a0c290c2a0c260c280c260c250c240c250c240c230c220c230c220c200c1f0c200c1f0c1e0c1d0c1e0c1a0c1c0c1a0c190c180c190c180c170c160c170c160c140c130c140c130c120c110c120c0e0c100c0e0c0d0c0c0c0d0c0c0c0b0c0a0c0b0c0a0c080c070c080c070c060c050c060c020c040c020c010c000c010c000bff0bfe0bff0bfe0bfc0bfb0bfc0bfb0bfa0bf90bfa0bf60bf80bf60bf50bf40bf50bf40bf30bf20bf30bf20bf00bef0bf00bef0bee0bed0bee0bea0bec0bea0be90be80be90be80be70be60be70be60be40be30be40be30be20be10be20bde0be00bde0bdd0bdc0bdd0bdc0bdb0bda0bdb0bda0bd80bd70bd80bd70bd60bd50bd60bd20bd40bd20bd10bd00bd10bd00bcf0bce0bcf0bce0bcc0bcb0bcc0bcb0bca0bc90bca0bc60bc80bc60bc50bc40bc50bc40bc30bc20bc30bc20bc00bbf0bc00bbf0bbe0bbd0bbe0bba0bbc0bba0bb90bb80bb90bb80bb70bb60bb70bb60bb40bb30bb40bb30bb20bb10bb20bae0bb00bae0bad0bac0bad0bac0bab0baa0bab0baa0ba80ba70ba80ba70ba60ba50ba60ba20ba40ba20ba10ba00ba10ba00b9f0b9e0b9f0b9e0b9c0b9b0b9c0b9b0b9a0b990b9a0b960b980b960b950b940b950b940b930b920b930b920b900b8f0b900b8f0b8e0b8d0b8e0b8a0b8c0b8a0b890b880b890b880b870b860b870b860b840b830b840b830b820b810b820b7e0b800b7e0b7d0b7c0b7d0b7c0b7b0b7a0b7b0b7a0b780b770b780b770b760b750b760b720b740b720b710b700b710b700b6f0b6e0b6f0b6e0b6c0b6b0b6c0b6b0b6a0b690b6a0b660b680b660b650b640b650b640b630b620b630b620b600b5f0b600b5f0b5e0b5d0b5e0b5a0b5c0b5a0b590b580b590b580b570b560b570b560b540b530b540b530b520b510b520b4e0b500b4e0b4d0b4c0b4d0b4c0b4b0b4a0b4b0b4a0b480b470b480b470b460b450b460b420b440b420b410b400b410b400b3f0b3e0b3f0b3e0b3c0b3b0b3c0b3b0b3a0b390b3a0b360b380b360b350b340b350b340b330b320b330b320b300b2f0b300b2f0b2e0b2d0b2e0b2a0b2c0b2a0b290b280b290b280b270b260b270b260b240b230b240b230b220b210b220b1e0b200b1e0b1d0b1c0b1d0b1c0b1b0b1a0b1b0b1a0b180b170b180b170b160b150b160b120b140b120b110b100b110b100b0f0b0e0b0f0b0e0b0c0b0b0b0c0b0b0b0a0b090b0a0b060b080b060b050b040b050b040b030b020b030b020b000aff0b000aff0afe0afd0afe0afa0afc0afa0af90af80af90af80af70af60af70af60af40af30af40af30af20af10af20aee0af00aee0aed0aec0aed0aec0aeb0aea0aeb0aea0ae80ae70ae80ae70ae60ae50ae60ae20ae40ae20ae10ae00ae10ae00adf0ade0adf0ade0adc0adb0adc0adb0ada0ad90ada0ad60ad80ad60ad50ad40ad50ad40ad30ad20ad30ad20ad00acf0ad00acf0ace0acd0ace0aca0acc0aca0ac90ac80ac90ac80ac70ac60ac70ac60ac40ac30ac40ac30ac20ac10ac20abe0ac00abe0abd0abc0abd0abc0abb0aba0abb0aba0ab80ab70ab80ab70ab60ab50ab60ab20ab40ab20ab10ab00ab10ab00aaf0aae0aaf0aae0aac0aab0aac0aab0aaa0aa90aaa0aa60aa80aa60aa50aa40aa50aa40aa30aa20aa30aa20aa00a9f0aa00a9f0a9e0a9d0a9e0a9a0a9c0a9a0a990a980a990a980a970a960a970a960a940a930a940a930a920a910a920a8e0a900a8e0a8d0a8c0a8d0a8c0a8b0a8a0a8b0a8a0a880a870a880a870a860a850a860a820a840a820a810a800a810a800a7f0a7e0a7f0a7e0a7c0a7b0a7c0a7b0a7a0a790a7a0a760a780a760a750a740a750a740a730a720a730a720a700a6f0a700a6f0a6e0a6d0a6e0a6a0a6c0a6a0a690a680a690a680a670a660a670a660a640a630a640a630a620a610a620a5e0a600a5e0a5d0a5c0a5d0a5c0a5b0a5a0a5b0a5a0a580a570a580a570a560a550a560a520a540a520a510a500a510a500a4f0a4e0a4f0a4e0a4c0a4b0a4c0a4b0a4a0a490a4a0a460a480a460a450a440a450a440a430a420a430a420a400a3f0a400a3f0a3e0a3d0a3e0a3a0a3c0a3a0a390a380a390a380a370a360a370a360a340a330a340a330a320a310a320a2e0a300a2e0a2d0a2c0a2d0a2c0a2b0a2a0a2b0a2a0a280a270a280a270a260a250a260a220a240a220a210a200a210a200a1f0a1e0a1f0a1e0a1c0a1b0a1c0a1b0a1a0a190a1a0a160a180a160a150a140a150a140a130a120a130a120a100a0f0a100a0f0a0e0a0d0a0e0a0a0a0c0a0a0a090a080a090a080a070a060a070a060a040a030a040a030a020a010a0209fe0a0009fe09fd09fc09fd09fc09fb09fa09fb09fa09f809f709f809f709f609f509f609f209f409f209f109f009f109f009ef09ee09ef09ee09ec09eb09ec09eb09ea09e909ea09e609e809e609e509e409e509e409e309e209e309e209e009df09e009df09de09dd09de09da09dc09da09d909d809d909d809d709d609d709d609d409d309d409d309d209d109d209ce09d009ce09cd09cc09cd09cc09cb09ca09cb09ca09c809c709c809c709c609c509c609c509c609c509c609c509c609c509c609c509c609c509c609c509c6086509c6086509c6086509c6086509c6086509c6086509c6086509c6086509c6086309c6086309c6086309c6086309c6086309c6086309c6085d09c6085d09c6085d09c6085d09c6085b09c6085b09c6085b09c6085b09c6084d09c6084d09c6084b09c6084b09c6084109c6084109c6083e09c6083e09c6083e09c6083e09c6083c09c6083c09c6083909c6083909c6083009c6083009c6083009c6083009c6082e09c6082e08190818081908180818081808180818081808180818081808180818081808180817081608170816081508120815081208150812081508120812081208120812081208120812081208120812081208120812081208120812080f080e080f080e080f0809080f0809080908020809080207ff07fc07ff07fc07fc07fc07fc07fc07fb07fc07fb07fc07fb07fa07fb07fa07f907f807f907f807f307f207f307f207f307f207f307f207e907e807e907e807e607e607e607e607e507e407e507e407e307e207e307e207df07e207df07e207df07dc07df07dc07d907d807d907d807d507d407d507d407d307d207d307d207d307d207d307d207d307d207d307d207d107d207d107d207d107d007d107d007cd07d007cd07d007ca07ca07ca07ca07ca07ca07ca07ca07c507bc07c507bc07bb07ba07bb07ba07bb07ba07bb07ba07b307b207b307b207b207b207b207b207af07a907af07a907a907a907a907a907a907a707a907a707a907a707a907a707a707a707a707a707a707a607a707a607a707a607a707a607a707a607a707a607a307a207a307a207a207a207a207a2079e07a2079e07a2079e079e079e079e079d079c079d079c079d079b079d079b079b079b079b079b079b079b079b079b079b079b079b079b079b079a079b079a0797079607970796079507960795079607950794079507940794078707940787078707860787078607850784078507840785078407850784077d077c077d077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c077c0779077807790778077907780779077807770774077707740773077007730770076e076e076e076e076d076e076d076e076d076c076d076c0769076807690768076707680767076807670766076707660767076607670766076507650765076507650764076507640761074e0761074e074d074e074d074e074d0748074d07480747074007470740073f073f073f073f073f073e073f073e073f073e073f073e07310730073107300731072807310728072507240725072407230724072307240723072207230722071d071c071d071c071b071b071b071b071b071a071b071a071b071a071b071a071907180719071807190718071907180717071207170712071107120711071207110710071107100711071007110710070d070a070d070a070907090709070907090709070907090709070807090708070707070707070707070702070707020701070207010702070107000701070006fd06f206fd06f206eb06ea06eb06ea06e706e606e706e606e706e606e706e606e506e506e506e506e506e406e506e406e306de06e306de06dd06de06dd06de06dd06dd06dd06dd06dd06d406dd06d406d306d306d306d306d306d306d306d306d306d306d306d306d306d206d306d206d306d206d306d206d106d206d106d206d106d206d106d206d106d206d106d206d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d106d006d106d006ce06c206ce06c206c006c206c006c206c006c006c006c006be06be06be06be06be06be06be06be06be06be06be06be06be06be06be06be06bc06bc06bc06bc06bc06b806bc06b806b806b806b806b806b806b806b806b806b806b806b806b806b806b806b806b806b406b406b406b406b206b406b206b406b206b406b206b406b206b206b206b206b206b206b206b206ae06ae06ae06ae06ac06ae06ac06ae06ac06ac06ac06ac06ac06ac06ac06ac06aa05e006aa05e005dd05dc05dd05dc05dd05dc05dd05dc05dc05dc05dc05dc05dc05dc05dc05dc05db05d805db05d805d705d805d705d805d705d805d705d805d705d605d705d605d505d405d505d405cd05cc05cd05cc05cd05cc05cd05cc05cb05cb05cb05cb05cb05c505cb05c505c505c505c505c505c505c405c505c405c505c405c505c405c105c105c105c105c105be05c105be05bd05be05bd05be05bd05be05bd05be05bd05bc05bd05bc05ba05ba05ba05ba05b905b805b905b805b805b805b805b805b805b805b805b805b405b405b405b405b405b405b405b405b205b205b205b205b205b205b205b205b105b105b105b105b105b005b105b005b105b005b105b005af05b005af05b005af05aa05af05aa05a905a805a905a805a205a205a205a2059f0593059f0593059f0593059f059305930593059305930591059005910590058f058e058f058e058d058e058d058e058d058c058d058c058c058c058c058c058c058c058c058c05870584058705840587058405870584058305830583058305830582058305820581057e0581057e057d057e057d057e057d057c057d057c057d057c057d057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c057c0577057c0577057c05770576057705760575057305750573057305730573057305730572057305720573057205730572057105710571057105710570057105700569056805690568056705680567056805670566056705660566056605660566056305180563051805170514051705140517051405170514051405140514051405140514051405140514050e0514050e050d050e050d050e050d050c050d050c050c050c050c050c05090506050905060509050605090506050605060506050605050505050505050505050405050504050304fc050304fc04fb04fc04fb04fc04fb04fc04fb04fc04fb04fa04fb04fa04fa04fa04fa04fa04f704f604f704f604f704e804f704e804e304e204e304e204e204e204e204e204e204dc04e204dc04d904dc04d904dc04d904d904d904d904d904d904d904d904d904d804d904d804d104d004d104d004d104b204d104b204ac04ac04ac04ac04ab04aa04ab04aa04a904a004a904a0049f04a0049f04a0049f049c049f049c049f049c049f049c04990498049904980497049604970496049704960497049604880488048804880487048804870488048704860487048604870486048704860487048604870486048504850485048504850485048504850485048404850484048504840485048404850484048504840477047604770476047604760476047604730476047304760473046a0473046a0466046504660465046404630464046304620461046204610462046104620461045e045d045e045d045c045b045c045b045a0459045a0459045a0459045a0459045a0459045a0459045804530458045304520451045204510452045104520451045004510450045104500450045004500450045004500450044d0448044d044804460448044604480446044304460443044204410442044104400441044004410440043f0440043f0440043f0440043f043f043a043f043a04380437043804370436043504360435043404350434043504340431043404310430042f0430042f042e042d042e042d042c042b042c042b042c042b042c042b04280427042804270428042704280427042404230424042304220423042204230422041f0422041f041e041f041e041f041e041b041e041b041a0419041a0419041a0419041a041904160415041604150414041304140413041204110412041104100411041004110410040f0410040f0410040f0410040f040f0409040f04090408040704080407040804070408040704060407040604070406040604060406040003ff040003ff03fe03ff03fe03ff03fe03fb03fe03fb03fa03f903fa03f903f803f703f803f703f603f503f603f503f603f503f603f503f603f503f603f503f403ef03f403ef03ee03ed03ee03ed03ee03ed03ee03ed03ee03ed03ee03ed03ec03e703ec03e703e603e503e603e503e403e303e403e303e403e303e403e303e003df03e003df03de03dd03de03dd03dc03dd03dc03dd03dc03db03dc03db03dc03db03dc03db03db03d503db03d503d403d303d403d303d203d103d203d103d203d103d203d103ce03cd03ce03cd03cc03cb03cc03cb03ca03c903ca03c903c803c903c803c903c803c503c803c503c403c303c403c303c403c303c403c303c003bf03c003bf03c003bf03c003bf03be03bf03be03bf03be03be03be03be03b903b703b903b703b603b703b603b703b603b303b603b303b203b103b203b103b003af03b003af03ae03ad03ae03ad03ae03ad03ae03ad03ac03ad03ac03ad03ac03ac03ac03ac03a703a503a703a503a403a503a403a503a403a303a403a303a403a303a403a303a303a003a303a003a303a003a303a0039e039d039e039d039d039d039d039d039d0395039d03950394039303940393039203930392039303920393039203930392039103920391039103910391039103910391039103910391038d0391038d0391038d0391038d038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c038c037b0379037b037903780379037803790378037903780379037803770378037703720371037203710370036f0370036f036e036f036e036f036e036b036e036b036a0369036a036903680367036803670366036503660365036603650366036503620361036203610360035f0360035f0360035f0360035f035e035f035e035f035e035e035e035e035e035e035e035e035c035c035c035c035403530354035303540353035403530350034f0350034f034e034d034e034d034c034b034c034b034a034b034a034b034a034b034a034b034a0349034a0349034a0349034a0349034903490349034903490349034903490343034203430342033c033b033c033b033a0339033a033903380339033803390338033503380335033403330334033303320331033203310330032f0330032f0330032f0330032f032e032f032e032f032e032e032e032e032e032e032e032e032b032e032b032e032b0328032b032803270326032703260320031f0320031f031e031d031e031d031e031d031e031d031c031d031c031d031c031c031c031c0317031503170315031403150314031503140315031403150314031303140313030e030d030e030d030c030b030c030b030c030b030c030b0308030703080307030603050306030503040303030403030302030303020303030202ff030202ff02fe02fd02fe02fd02fc02fb02fc02fb02fc02fb02fc02fb02fa02fb02fa02fb02fa02fb02fa02fb02fa02fa02fa02fa02fa02fa02fa02fa02f002fa02f002fa02f002ed02f002ed02ec02eb02ec02eb02ea02e902ea02e902e802e702e802e702e802e702e802e702e402e302e402e302e202e302e202e302e202df02e202df02de02df02de02df02de02db02de02db02da02d902da02d902d802d702d802d702d602d502d602d502d602d502d602d502d402d502d402d502d402d402d402d402ce02cd02ce02cd02cc02cd02cc02cd02cc02cb02cc02cb02cc02cb02cc02cb02cb02cb02cb02cb02cb02c902cb02c902cb02c902cb02c902c902c702c902c702c702be02c702be02bc02bb02bc02bb02ba02bb02ba02bb02ba02b702ba02b702b602b502b602b502b402b302b402b302b202b102b202b102b202b102b202b102b202b102b202b102b002b102b002b102b002b002b002b002b002b002b002b002b002aa02b002aa02a902a302a902a302a202a102a202a102a0029f02a0029f02a0029f02a0029f029c029b029c029b029a029b029a029b029a0299029a0299029a0299029a0299029a0299029a029902990299029902990299028f0299028f028e028d028e028d028e028d028e028d028a0289028a02890288028702880287028602850286028502840285028402850284028102840281028000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def gCode : ℕ := 0xd3b0d3a0d390d3a0d390d380d370d380d370d360d350d360d350d340d330d340d310d320d310d300d2f0d300d2f0d2e0d2d0d2e0d2d0d2c0d2b0d2c0d2b0d2a0d290d2a0d270d280d270d260d250d260d250d240d230d240d230d220d210d220d210d200d1f0d200d1d0d1e0d1d0d1c0d1b0d1c0d1b0d1a0d190d1a0d190d180d170d180d170d160d150d160d130d140d130d120d110d120d110d100d0f0d100d0f0d0e0d0d0d0e0d0d0d0c0d0b0d0c0d090d0a0d090d080d070d080d070d060d050d060d050d040d030d040d030d020d010d020cff0d000cff0cfe0cfd0cfe0cfd0cfc0cfb0cfc0cfb0cfa0cf90cfa0cf90cf80cf70cf80cf50cf60cf50cf40cf30cf40cf30cf20cf10cf20cf10cf00cef0cf00cef0cee0ced0cee0ceb0cec0ceb0cea0ce90cea0ce90ce80ce70ce80ce70ce60ce50ce60ce50ce40ce30ce40ce10ce20ce10ce00cdf0ce00cdf0cde0cdd0cde0cdd0cdc0cdb0cdc0cdb0cda0cd90cda0cd70cd80cd70cd60cd50cd60cd50cd40cd30cd40cd30cd20cd10cd20cd10cd00ccf0cd00ccd0cce0ccd0ccc0ccb0ccc0ccb0cca0cc90cca0cc90cc80cc70cc80cc70cc60cc50cc60cc30cc40cc30cc20cc10cc20cc10cc00cbf0cc00cbf0cbe0cbd0cbe0cbd0cbc0cbb0cbc0cb90cba0cb90cb80cb70cb80cb70cb60cb50cb60cb50cb40cb30cb40cb30cb20cb10cb20caf0cb00caf0cae0cad0cae0cad0cac0cab0cac0cab0caa0ca90caa0ca90ca80ca70ca80ca50ca60ca50ca40ca30ca40ca30ca20ca10ca20ca10ca00c9f0ca00c9f0c9e0c9d0c9e0c9b0c9c0c9b0c9a0c990c9a0c990c980c970c980c970c960c950c960c950c940c930c940c910c920c910c900c8f0c900c8f0c8e0c8d0c8e0c8d0c8c0c8b0c8c0c8b0c8a0c890c8a0c870c880c870c860c850c860c850c840c830c840c830c820c810c820c810c800c7f0c800c7d0c7e0c7d0c7c0c7b0c7c0c7b0c7a0c790c7a0c790c780c770c780c770c760c750c760c730c740c730c720c710c720c710c700c6f0c700c6f0c6e0c6d0c6e0c6d0c6c0c6b0c6c0c690c6a0c690c680c670c680c670c660c650c660c650c640c630c640c630c620c610c620c5f0c600c5f0c5e0c5d0c5e0c5d0c5c0c5b0c5c0c5b0c5a0c590c5a0c590c580c570c580c550c560c550c540c530c540c530c520c510c520c510c500c4f0c500c4f0c4e0c4d0c4e0c4b0c4c0c4b0c4a0c490c4a0c490c480c470c480c470c460c450c460c450c440c430c440c410c420c410c400c3f0c400c3f0c3e0c3d0c3e0c3d0c3c0c3b0c3c0c3b0c3a0c390c3a0c370c380c370c360c350c360c350c340c330c340c330c320c310c320c310c300c2f0c300c2d0c2e0c2d0c2c0c2b0c2c0c2b0c2a0c290c2a0c290c280c270c280c270c260c250c260c230c240c230c220c210c220c210c200c1f0c200c1f0c1e0c1d0c1e0c1d0c1c0c1b0c1c0c190c1a0c190c180c170c180c170c160c150c160c150c140c130c140c130c120c110c120c0f0c100c0f0c0e0c0d0c0e0c0d0c0c0c0b0c0c0c0b0c0a0c090c0a0c090c080c070c080c050c060c050c040c030c040c030c020c010c020c010c000bff0c000bff0bfe0bfd0bfe0bfb0bfc0bfb0bfa0bf90bfa0bf90bf80bf70bf80bf70bf60bf50bf60bf50bf40bf30bf40bf10bf20bf10bf00bef0bf00bef0bee0bed0bee0bed0bec0beb0bec0beb0bea0be90bea0be70be80be70be60be50be60be50be40be30be40be30be20be10be20be10be00bdf0be00bdd0bde0bdd0bdc0bdb0bdc0bdb0bda0bd90bda0bd90bd80bd70bd80bd70bd60bd50bd60bd30bd40bd30bd20bd10bd20bd10bd00bcf0bd00bcf0bce0bcd0bce0bcd0bcc0bcb0bcc0bc90bca0bc90bc80bc70bc80bc70bc60bc50bc60bc50bc40bc30bc40bc30bc20bc10bc20bbf0bc00bbf0bbe0bbd0bbe0bbd0bbc0bbb0bbc0bbb0bba0bb90bba0bb90bb80bb70bb80bb50bb60bb50bb40bb30bb40bb30bb20bb10bb20bb10bb00baf0bb00baf0bae0bad0bae0bab0bac0bab0baa0ba90baa0ba90ba80ba70ba80ba70ba60ba50ba60ba50ba40ba30ba40ba10ba20ba10ba00b9f0ba00b9f0b9e0b9d0b9e0b9d0b9c0b9b0b9c0b9b0b9a0b990b9a0b970b980b970b960b950b960b950b940b930b940b930b920b910b920b910b900b8f0b900b8d0b8e0b8d0b8c0b8b0b8c0b8b0b8a0b890b8a0b890b880b870b880b870b860b850b860b830b840b830b820b810b820b810b800b7f0b800b7f0b7e0b7d0b7e0b7d0b7c0b7b0b7c0b790b7a0b790b780b770b780b770b760b750b760b750b740b730b740b730b720b710b720b6f0b700b6f0b6e0b6d0b6e0b6d0b6c0b6b0b6c0b6b0b6a0b690b6a0b690b680b670b680b650b660b650b640b630b640b630b620b610b620b610b600b5f0b600b5f0b5e0b5d0b5e0b5b0b5c0b5b0b5a0b590b5a0b590b580b570b580b570b560b550b560b550b540b530b540b510b520b510b500b4f0b500b4f0b4e0b4d0b4e0b4d0b4c0b4b0b4c0b4b0b4a0b490b4a0b470b480b470b460b450b460b450b440b430b440b430b420b410b420b410b400b3f0b400b3d0b3e0b3d0b3c0b3b0b3c0b3b0b3a0b390b3a0b390b380b370b380b370b360b350b360b330b340b330b320b310b320b310b300b2f0b300b2f0b2e0b2d0b2e0b2d0b2c0b2b0b2c0b290b2a0b290b280b270b280b270b260b250b260b250b240b230b240b230b220b210b220b1f0b200b1f0b1e0b1d0b1e0b1d0b1c0b1b0b1c0b1b0b1a0b190b1a0b190b180b170b180b150b160b150b140b130b140b130b120b110b120b110b100b0f0b100b0f0b0e0b0d0b0e0b0b0b0c0b0b0b0a0b090b0a0b090b080b070b080b070b060b050b060b050b040b030b040b010b020b010b000aff0b000aff0afe0afd0afe0afd0afc0afb0afc0afb0afa0af90afa0af70af80af70af60af50af60af50af40af30af40af30af20af10af20af10af00aef0af00aed0aee0aed0aec0aeb0aec0aeb0aea0ae90aea0ae90ae80ae70ae80ae70ae60ae50ae60ae30ae40ae30ae20ae10ae20ae10ae00adf0ae00adf0ade0add0ade0add0adc0adb0adc0ad90ada0ad90ad80ad70ad80ad70ad60ad50ad60ad50ad40ad30ad40ad30ad20ad10ad20acf0ad00acf0ace0acd0ace0acd0acc0acb0acc0acb0aca0ac90aca0ac90ac80ac70ac80ac50ac60ac50ac40ac30ac40ac30ac20ac10ac20ac10ac00abf0ac00abf0abe0abd0abe0abb0abc0abb0aba0ab90aba0ab90ab80ab70ab80ab70ab60ab50ab60ab50ab40ab30ab40ab10ab20ab10ab00aaf0ab00aaf0aae0aad0aae0aad0aac0aab0aac0aab0aaa0aa90aaa0aa70aa80aa70aa60aa50aa60aa50aa40aa30aa40aa30aa20aa10aa20aa10aa00a9f0aa00a9d0a9e0a9d0a9c0a9b0a9c0a9b0a9a0a990a9a0a990a980a970a980a970a960a950a960a930a940a930a920a910a920a910a900a8f0a900a8f0a8e0a8d0a8e0a8d0a8c0a8b0a8c0a890a8a0a890a880a870a880a870a860a850a860a850a840a830a840a830a820a810a820a7f0a800a7f0a7e0a7d0a7e0a7d0a7c0a7b0a7c0a7b0a7a0a790a7a0a790a780a770a780a750a760a750a740a730a740a730a720a710a720a710a700a6f0a700a6f0a6e0a6d0a6e0a6b0a6c0a6b0a6a0a690a6a0a690a680a670a680a670a660a650a660a650a640a630a640a610a620a610a600a5f0a600a5f0a5e0a5d0a5e0a5d0a5c0a5b0a5c0a5b0a5a0a590a5a0a570a580a570a560a550a560a550a540a530a540a530a520a510a520a510a500a4f0a500a4d0a4e0a4d0a4c0a4b0a4c0a4b0a4a0a490a4a0a490a480a470a480a470a460a450a460a430a440a430a420a410a420a410a400a3f0a400a3f0a3e0a3d0a3e0a3d0a3c0a3b0a3c0a390a3a0a390a380a370a380a370a360a350a360a350a340a330a340a330a320a310a320a2f0a300a2f0a2e0a2d0a2e0a2d0a2c0a2b0a2c0a2b0a2a0a290a2a0a290a280a270a280a250a260a250a240a230a240a230a220a210a220a210a200a1f0a200a1f0a1e0a1d0a1e0a1b0a1c0a1b0a1a0a190a1a0a190a180a170a180a170a160a150a160a150a140a130a140a110a120a110a100a0f0a100a0f0a0e0a0d0a0e0a0d0a0c0a0b0a0c0a0b0a0a0a090a0a0a070a080a070a060a050a060a050a040a030a040a030a020a010a020a010a0009ff0a0009fd09fe09fd09fc09fb09fc09fb09fa09f909fa09f909f809f709f809f709f609f509f609f309f409f309f209f109f209f109f009ef09f009ef09ee09ed09ee09ed09ec09eb09ec09e909ea09e909e809e709e809e709e609e509e609e509e409e309e409e309e209e109e209df09e009df09de09dd09de09dd09dc09db09dc09db09da09d909da09d909d809d709d809d509d609d509d409d309d409d309d209d109d209d109d009cf09d009cf09ce09cd09ce09cb09cc09cb09ca09c909ca09c909c809c709c809c709c609c509c609c509c409c309c409c109c209c109c009bf09c009bf09be09bd09be09bd09bc09bb09bc09bb09ba09b909ba09b709b809b709b609b509b609b509b409b309b409b309b209b109b209b109b009af09b009ad09ae09ad09ac09ab09ac09ab09aa09a909aa09a909a809a709a809a709a609a509a609a309a409a309a209a109a209a109a0099f09a0099f099e099d099e099d099c099b099c0999099a0999099809970998099709960995099609950994099309940993099209910992098f0990098f098e098d098e098d098c098b098c098b098a0989098a0989098809870988098509860985098409830984098309820981098209810980097f0980097f097e097d097e097b097c097b097a0979097a0979097809770978097709760975097609750974097309740971097209710970096f0970096f096e096d096e096d096c096b096c096b096a0969096a0967096809670966096509660965096409630964096309620961096209610960095f0960095d095e095d095c095b095c095b095a0959095a0959095809570958095709560955095609530954095309520951095209510950094f0950094f094e094d094e094d094c094b094c0949094a0949094809470948094709460945094609450944094309440943094209410942093f0940093f093e093d093e093d093c093b093c093b093a0939093a0939093809370938093509360935093409330934093309320931093209310930092f0930092f092e092d092e092b092c092b092a0929092a0929092809270928092709260925092609250924092309240921092209210920091f0920091f091e091d091e091d091c091b091c091b091a0919091a0917091809170916091509160915091409130914091309120911091209110910090f0910090d090e090d090c090b090c090b090a0909090a090909080907090809070906090509060903090409030902090109020901090008ff090008ff08fe08fd08fe08fd08fc08fb08fc08f908fa08f908f808f708f808f708f608f508f608f508f408f308f408f308f208f108f208ef08f008ef08ee08ed08ee08ed08ec08eb08ec08eb08ea08e908ea08e908e808e708e808e508e608e508e408e308e408e308e208e108e208e108e008df08e008df08de08dd08de08db08dc08db08da08d908da08d908d808d708d808d708d608d508d608d508d408d308d408d108d208d108d008cf08d008cf08ce08cd08ce08cd08cc08cb08cc08cb08ca08c908ca08c708c808c708c608c508c608c508c408c308c408c308c208c108c208c108c008bf08c008bd08be08bd08bc08bb08bc08bb08ba08b908ba08b908b808b708b808b708b608b508b608b308b408b308b208b108b208b108b008af08b008af08ae08ad08ae08ad08ac08ab08ac08a908aa08a908a808a708a808a708a608a508a608a508a408a308a408a308a208a108a2089f08a0089f089e089d089e089d089c089b089c089b089a0899089a0899089808970898089508960895089408930894089308920891089208910890088f0890088f088e088d088e088b088c088b088a0889088a0889088808870888088708860885088608850884088308840881088208810880087f0880087f087e087d087e087d087c087b087c087b087a0879087a0877087808770876087508760875087408730874087308720871087208710870086f0870086d086e086d086c086b086c086b086a0869086a0869086808670868086708660865086608630864086308620861086208610860085f0860085f085e085d085e085d085c085b085c0859085a0859085808570858085708560855085608550854085308540853085208510852084f0850084f084e084d084e084d084c084b084c084b084a0849084a0849084808470848084508460845084408430844084308420841084208410840083f0840083f083e083d083e083b083c083b083a0839083a0839083808370838083708360835083608350834083308340831083208310830082f0830082f082e082d082e082d082c082b082c082b082a0829082a0827082808270826082508260825082408230824082308220821082208210820081f0820081d081e081d081c081b081c081b081a0819081a0819081808170818081708160815081608130814081308120811081208110810080f0810080f080e080d080e080d080c080b080c0809080a080908080807080808070806080508060805080408030804080308020801080207ff080007ff07fe07fd07fe07fd07fc07fb07fc07fb07fa07f907fa07f907f807f707f807f507f607f507f407f307f407f307f207f107f207f107f007ef07f007ef07ee07ed07ee07eb07ec07eb07ea07e907ea07e907e807e707e807e707e607e507e607e507e407e307e407e107e207e107e007df07e007df07de07dd07de07dd07dc07db07dc07db07da07d907da07d707d807d707d607d507d607d507d407d307d407d307d207d107d207d107d007cf07d007cf07d007cf07d007cf07d007cf07d007cf07d007cf07d007cf07d0076707d0076707d0076707d0076707d0076707d0076707d0076707d0076707d0076507d0076507d0076507d0076507d0076507d0076507d0076107d0076107d0075f07d0075f07d0075d07d0075d07d0075d07d0075d07d0075507d0075507d0075307d0075307d0074d07d0074d07d0074907d0074907d0074907d0074907d0074707d0074707d0074507d0074507d0073f07d0073f07d0073f07d0073f07d0073d07d0073d07320731073207310730072f0730072f072e072d072e072d072e072d072e072d072c072b072c072b072a0729072a0729072a0729072a072907280729072807290728072707280727072607250726072507240723072407230720071f0720071f0720071d0720071d071c0717071c07170714071307140713071207110712071107100711071007110710070f0710070f070e070d070e070d0708070707080707070807070708070707040703070407030702070107020701070006fd070006fd06fc06fb06fc06fb06fa06fb06fa06fb06fa06f706fa06f706f406f306f406f306f206f106f206f106f006ef06f006ef06f006ef06f006ef06f006ed06f006ed06ec06ed06ec06ed06ec06eb06ec06eb06ea06eb06ea06eb06e806e706e806e706e606e506e606e506e206db06e206db06da06d906da06d906da06d906da06d906d606d506d606d506d406d306d406d306d206cd06d206cd06cc06cd06cc06cd06cc06cb06cc06cb06cc06cb06cc06cb06ca06c906ca06c906c806c706c806c706c806c706c806c706c806c706c806c706c406c306c406c306c206c106c206c106c006c106c006c106c006bf06c006bf06be06bd06be06bd06be06bb06be06bb06ba06bb06ba06bb06ba06bb06ba06bb06ba06bb06ba06bb06ba06b906ba06b906b606b506b606b506b406b506b406b506b406b306b406b306b206a906b206a906a806a706a806a706a606a506a606a506a606a506a606a506a206a106a206a106a0069f06a0069f069e069d069e069d069e069d069e069d069e069d069e069d069c069b069c069b069a0699069a06990698069706980697069806950698069506940693069406930692069106920691068e068d068e068d068c068d068c068d068c068b068c068b068a0689068a068906880689068806890688068706880687068806850688068506840683068406830682068106820681068006730680067306720673067206730672066f0672066f066e0667066e0667066606650666066506640663066406630664066306640663065e065d065e065d065e0659065e06590656065506560655065406550654065506540653065406530650064f0650064f064e064d064e064d064c064b064c064b064c064b064c064b064a0649064a0649064a0649064a064906480643064806430642064306420643064206410642064106420641064206410640063d0640063d063c063b063c063b063c063b063c063b063a0639063a06390638063706380637063606330636063306320633063206330632063106320631063006290630062906240623062406230620061f0620061f0620061f0620061f061e061d061e061d061c061b061c061b061a0615061a0615061406150614061506140613061406130612060d0612060d060c060b060c060b060a060b060a060b060a060b060a060b060a0609060a0609060a0609060a060906080609060806090608060906080609060806090608060906080607060806070606060506060605060406030604060306040603060406030602060106020601060005ff060005ff05fe05f305fe05f305f205f305f205f305f205f105f205f105f005ef05f005ef05f005ef05f005ef05ee05ed05ee05ed05ee05ed05ee05ed05ec05eb05ec05eb05ec05e905ec05e905e805e705e805e705e605e705e605e705e605e505e605e505e605e505e605e505e405e305e405e305e205e305e205e305e205e305e205e305e205e105e205e105e005df05e005df05dc05db05dc05db05da05db05da05db05da05d905da05d905d805d705d805d705d6058f05d6058f058e058d058e058d058e058d058e058d058c058b058c058b058a0589058a058905880585058805850584058505840585058405850584058505840581058405810580057f0580057f057a0579057a0579057a0579057a0579057805770578057705760573057605730572057305720573057205710572057105720571057205710570056f0570056f056e056b056e056b056a056b056a056b056a056b056a056b056a0569056a056905680567056805670566056505660565056405650564056505640563056405630560055f0560055f0560055f0560055f055e055d055e055d055e055d055e055d055c055b055c055b055a0559055a0559055a0559055a0559055805590558055905580555055805550554055305540553054e054d054e054d054a0543054a0543054a0543054a054305420543054205430540053f0540053f053e053d053e053d053c053d053c053d053c053b053c053b053a053b053a053b053a0539053a05390536053505360535053605330536053305320531053205310530052f0530052f052e052b052e052b052a052b052a052b052a0529052a0529052a0527052a0527052605270526052705260525052605250526052505260525052605250526052505260525052605250526052505260525052405250524052505220521052205210520051d0520051d051c051d051c051d051c051b051c051b051c051b051c051b051a0519051a051905180517051805170510050f0510050f050e050f050e050f050e050d050e050d050c050b050c050b050804ed050804ed04ec04eb04ec04eb04ec04e904ec04e904e804e704e804e704e604e504e604e504e404e104e404e104e004e104e004e104e004df04e004df04de04dd04de04dd04da04d904da04d904da04d904da04d904d804d704d804d704d604d504d604d504d404d304d404d304d204cf04d204cf04ce04cf04ce04cf04ce04cf04ce04cf04ce04cd04ce04cd04cc04cb04cc04cb04c804c704c804c704c804bb04c804bb04b804b704b804b704b604b704b604b704b604b104b604b104b004b104b004b104b004af04b004af04ae04ad04ae04ad04ac04ab04ac04ab04a804a704a804a704a8049f04a8049f049a0499049a0499049804970498049704960491049604910490049104900491048e048d048e048d048e048d048e048d048c048b048c048b048a0489048a0489048a0487048a0487048204810482048104800481048004810480047f0480047f0480047f0480047f0480047f0480047f047e047d047e047d047c047b047c047b047a0479047a0479047a0479047a0479047a0477047a04770470046f0470046f046e046d046e046d046c046d046c046d046c0467046c0467046404630464046304620461046204610460045f0460045f0460045f0460045f045c045b045c045b045a0459045a045904580457045804570458045704580457045804570458045704540451045404510450044f0450044f0450044f0450044f044e044f044e044f044c044b044c044b044c044b044c044b0448044504480445044404450444044504440441044404410440043f0440043f043e043f043e043f043e043d043e043d043e043b043e043b043a0437043a04370436043504360435043404330434043304320433043204330432042f0432042f042e042d042e042d042c042b042c042b042a0429042a0429042a0429042a042904260425042604250426042504260425042204210422042104200421042004210420041d0420041d041c041d041c041d041c0419041c041904180417041804170418041704180417041404130414041304120411041204110410040f0410040f040e040f040e040f040e040d040e040d040e040b040e040b040a0407040a0407040604050406040504060405040604050404040504040405040204010402040103fe03fd03fe03fd03fc03fd03fc03fd03fc03f903fc03f903f803f703f803f703f603f503f603f503f403f303f403f303f403f303f403f303f403f303f403f303f003ed03f003ed03ec03eb03ec03eb03ec03eb03ec03eb03ec03eb03ec03eb03e803e503e803e503e403e303e403e303e203e103e203e103e203e103e203e103de03dd03de03dd03dc03db03dc03db03da03db03da03db03da03d903da03d903da03d703da03d703d603d303d603d303d203d103d203d103d003cf03d003cf03d003cf03d003cf03cc03cb03cc03cb03ca03c903ca03c903c803c703c803c703c603c703c603c703c603c303c603c303c203c103c203c103c203c103c203c103be03bd03be03bd03be03bd03be03bd03bc03bd03bc03bd03ba03b903ba03b903b603b503b603b503b403b503b403b503b403b103b403b103b003af03b003af03ae03ad03ae03ad03ac03ab03ac03ab03ac03ab03ac03ab03aa03ab03aa03ab03a803a703a803a703a403a303a403a303a203a303a203a303a203a103a203a103a2039f03a2039f039e039d039e039d039e039d039e039d039c039b039c039b039a0399039a039903980393039803930392039103920391039003910390039103900391039003910390038d0390038d038c038d038c038d038c038d038c038d038c038b038c038b038c038b038c038b038a0389038a0389038803870388038703860387038603870386038503860385038403830384038303780377037803770376037703760377037603770376037703760373037603730370036f0370036f036e036d036e036d036c036d036c036d036c0369036c036903680367036803670366036503660365036403630364036303640363036403630360035f0360035f035e035d035e035d035e035d035e035d035c035d035c035d035c035b035c035b035a0359035a0359035803570358035703520351035203510352035103520351034e034d034e034d034c034b034c034b034a0349034a0349034803490348034903480349034803490348034703480347034803450348034503440343034403430344034303440343033e033d033e033d033a0339033a033903380337033803370336033703360337033603330336033303320331033203310330032f0330032f032e032d032e032d032e032d032e032d032c032d032c032d032a0329032a0329032a0329032a0329032803290328032903260323032603230322032103220321031e031d031e031d031c031b031c031b031c031b031c031b031a031b031a031b03180317031803170314031303140313031203130312031303120313031203130312030f0312030f030c030b030c030b030a0309030a0309030a0309030a03090306030503060305030403030304030303020301030203010300030103000301030002fd030002fd02fc02fb02fc02fb02fa02f902fa02f902fa02f902fa02f902f802f902f802f902f802f902f802f902f602f502f602f502f402f302f402f302ee02f302ee02f302ee02eb02ee02eb02ea02e902ea02e902e802e702e802e702e602e502e602e502e602e502e602e502e202e102e202e102e002e102e002e102e002dd02e002dd02dc02dd02dc02dd02dc02d902dc02d902d802d702d802d702d602d502d602d502d402d302d402d302d402d302d402d302d202d302d202d302d002cf02d002cf02cc02cb02cc02cb02ca02cb02ca02cb02ca02c902ca02c902ca02c902ca02c902c802c702c802c702c602c502c602c502c602c502c602c502c402c102c402c102c002bb02c002bb02ba02b902ba02b902b802b902b802b902b802b502b802b502b402b302b402b302b202b102b202b102b002af02b002af02b002af02b002af02b002af02b002af02ae02af02ae02af02ac02ab02ac02ab02aa02ab02aa02ab02aa02a502aa02a502a402a102a402a102a0029f02a0029f029e029d029e029d029e029d029e029d029a0299029a0299029802990298029902980297029802970298029702980297029802950298029502940293029402930292028d0292028d028c028b028c028b028c028b028c028b02880287028802870286028502860285028402830284028302820283028202830282027f0282027f027e0000027e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def prefCode : ℕ := 0x29a029a029a029a029a029a029a029a02990299029902990299029902990299029902990299029902990299029902990299029902980298029802980298029802980298029802980298029802980298029802980298029802970297029702970297029702970297029702970297029702970297029702970297029702960296029602960296029602960296029602960295029502950295029402940294029402930293029302930293029302930293029302930293029302920292029202920292029202910291029102910291029102900290029002900290029002900290028f028f028f028f028e028e028e028e028e028e028e028e028d028d028c028c028c028c028c028c028c028c028b028b028b028b028b028b028b028b028a028a028a028a028a028a028a028a028a028a028902890289028902880288028802880288028802880288028802880288028802880288028702870287028702870287028602860286028602860286028602860286028602860286028502850284028402840284028402840284028402840284028402840284028402840284028302830283028302830283028302830283028302830283028302830283028302830283028202820281028102810281028102810281028102810281028102810281028102810281028002800280028002800280028002800280028002800280028002800280028002800280027f027f027f027f027f027f027f027f027f027f027f027f027f027f027e027e027d027d027c027c027c027c027c027c027c027c027c027c027b027b027b027b027b027b027b027b027a027a027a027a027a027a027a027a027a027a027a027a027a027a027a027a027a027a027902790279027902790279027902790279027902790279027802780278027802780278027702770277027702770277027702770277027702770277027702770276027602760276027502750275027502740274027402740274027402740274027402740274027402740274027302730273027302730273027202720271027102710271027102710271027102710271027002700270027002700270027002700270027002700270027002700270027002700270026f026f026f026f026f026f026e026e026e026e026e026e026e026e026e026e026e026e026d026d026d026d026c026c026c026c026c026c026c026c026c026c026c026c026c026c026b026b026b026b026b026b026b026b026b026b026b026b026b026b026b026b026b026b026a026a026a026a026a026a026a026a026a026a026a026a026a026a026a026a026a026a026902690269026902690269026902690268026802680268026802680268026802680268026702670267026702670267026702670267026702670267026702670267026702670267026602660266026602660266026602660266026602660266026602660265026502650265026402640264026402640264026402640264026402640264026402640264026402640264026302630263026302630263026302630263026302630263026302630263026302630263026202620262026202620262026202620262026202610261026102610261026102600260025f025f025f025f025e025e025e025e025e025e025e025e025e025e025e025e025e025e025d025d025d025d025d025d025d025d025d025d025d025d025d025d025d025d025d025d025c025c025c025c025c025c025b025b025b025b025b025b025b025b025b025b025b025b025a025a025a025a025a025a025a025a025a025a025a025a025a025a025a025a025a025a02590259025902590259025902590259025902590259025902590259025902590259025902580258025702570257025702560256025602560256025602560256025602560256025602550255025502550255025502550255025502550255025502550255025502550255025502540254025402540254025402540254025402540254025402540254025402540253025302520252025202520252025202520252025202520252025202520252025202520252025202510251025002500250025002500250025002500250025002500250024f024f024f024f024e024e024e024e024e024e024e024e024e024e024e024e024d024d024c024c024c024c024b024b024b024b024b024b024b024b024b024b024b024b024b024b024b024b024b024b024a024a024a024a024a024a024a024a024a024a024a024a024a024a024a024a024a024a024902490249024902490249024902490248024802480248024702470247024702470247024602460246024602460246024602460246024602460246024602460246024602460246024502450245024502450245024502450245024502440244024402440244024402440244024302430243024302420242024202420242024202420242024202420242024202420242024102410241024102410241024102410241024102410241024102410241024102410241024002400240024002400240024002400240024002400240024002400240024002400240023f023f023f023f023f023f023e023e023e023e023e023e023e023e023e023e023e023e023d023d023d023d023d023d023d023d023d023d023d023d023d023d023d023d023d023d023c023c023c023c023c023c023c023c023c023c023c023c023b023b023a023a023a023a023902390239023902390239023902390239023902390239023902390239023902390239023802380238023802380238023802380238023802380238023802380238023802380238023702370237023702370237023702370237023702360236023602360236023602360236023502350235023502350235023502350235023502350235023502350235023502350235023402340234023402340234023402340234023402340234023402340234023402340234023302330232023202320232023102310231023102310231023102310231023102300230022f022f022f022f022f022f022f022f022f022f022f022f022f022f022f022f022f022f022e022e022e022e022e022e022e022e022d022d022d022d022d022d022d022d022d022d022c022c022b022b022b022b022b022b022b022b022b022b022b022b022b022b022b022b022a022a022a022a022a022a022a022a022a022a022a022a022a022a022a022a022a022a022902290229022902290229022902290229022902280228022802280228022802270227022602260226022602250225022502250225022502250225022502250225022502250225022402240224022402240224022402240224022402240224022402240224022402240224022302230223022302230223022302230223022302230223022202220222022202220222022102210221022102210221022102210221022102210221022102210221022102210221022002200220022002200220022002200220022002200220022002200220022002200220021f021f021f021f021f021f021f021f021e021e021e021e021e021e021e021e021e021e021d021d021d021d021d021d021d021d021d021d021d021d021d021d021d021d021d021d021c021c021c021c021c021c021c021c021c021c021b021b021b021b021b021b021b021b021a021a021a021a02190219021902190219021902190219021902190219021902190219021802180218021802180218021802180218021802180218021802180218021802180218021702170217021702170217021702170216021602160216021602160216021602160216021502150215021502150215021502150215021502150215021502150215021502150215021402140214021402140214021402140214021402140214021402140214021402140214021302130213021302130213021302130213021302130213021202120211021102110211021002100210021002100210021002100210021002100210021002100210021002100210020f020f020f020f020f020f020e020e020e020e020e020e020e020e020e020e020d020d020c020c020c020c020c020c020c020c020c020c020b020b020b020b020b020b020b020b020a020a020a020a020a020a020a020a020a020a020a020a020a020a020a020a020a020a02090209020902090209020902090209020802080208020802080208020802080208020802070207020702070207020702060206020602060206020602060206020602060206020602050205020502050205020502050205020502050205020502050205020502050205020502040204020402040204020402030203020302030203020302030203020302030203020302020202020102010201020102010201020102010201020102000200020002000200020001ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01ff01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fd01fd01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fb01fa01fa01fa01fa01f901f901f901f901f901f901f901f901f801f801f801f801f701f701f701f701f701f701f601f601f601f601f601f601f601f601f601f601f601f601f601f601f601f601f601f601f501f501f501f501f501f501f501f501f501f501f501f501f501f501f501f501f501f501f401f401f401f401f401f401f401f401f301f301f301f301f301f301f301f301f301f301f201f201f201f201f201f201f201f201f201f201f201f201f201f201f201f201f201f201f101f101f101f101f001f001f001f001ef01ef01ef01ef01ef01ef01ef01ef01ef01ef01ee01ee01ee01ee01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ed01ec01ec01ec01ec01ec01ec01ec01ec01eb01eb01eb01eb01eb01eb01eb01eb01eb01eb01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01ea01e901e901e901e901e901e901e901e901e901e901e901e901e901e901e901e901e901e901e801e801e801e801e801e801e801e801e801e801e801e801e701e701e701e701e701e701e601e601e601e601e601e601e601e601e601e601e601e601e601e601e501e501e501e501e401e401e401e401e401e401e401e401e401e401e401e401e401e401e401e401e401e401e301e301e301e301e301e301e301e301e301e301e301e301e301e301e301e301e301e301e201e201e201e201e201e201e201e201e201e201e101e101e101e101e101e101e101e101e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001e001df01df01de01de01de01de01dd01dd01dc01dc01dc01dc01dc01dc01dc01dc01dc01dc01db01db01db01db01db01db01da01da01da01da01da01da01da01da01da01da01da01da01d901d901d901d901d901d901d901d901d901d901d901d901d901d901d901d901d901d901d801d801d801d801d801d801d801d801d801d801d801d801d801d801d801d801d801d801d701d701d601d601d601d601d601d601d601d601d601d601d601d601d601d601d501d501d401d401d401d401d401d401d401d401d401d401d301d301d301d301d301d301d301d301d201d201d201d201d201d201d201d201d201d201d201d201d201d201d201d201d101d101d001d001d001d001d001d001d001d001d001d001cf01cf01cf01cf01cf01cf01cf01cf01ce01ce01ce01ce01cd01cd01cd01cd01cd01cd01cd01cd01cd01cd01cd01cd01cd01cd01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cc01cb01cb01cb01cb01cb01cb01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01ca01c901c901c901c901c901c901c901c901c901c901c901c901c901c901c901c901c901c901c801c801c801c801c801c801c801c801c701c701c701c701c701c701c701c701c701c701c601c601c601c601c601c601c601c601c601c601c501c501c501c501c501c501c501c501c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c401c301c301c301c301c201c201c201c201c201c201c201c201c201c201c201c201c201c201c101c101c101c101c101c101c101c101c001c001c001c001c001c001c001c001c001c001bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01bf01be01be01be01be01be01be01bd01bd01bd01bd01bd01bd01bd01bd01bd01bd01bd01bd01bc01bc01bc01bc01bc01bc01bc01bc01bc01bc01bc01bc01bc01bc01bb01bb01bb01bb01ba01ba01ba01ba01ba01ba01ba01ba01ba01ba01ba01ba01ba01ba01b901b901b901b901b801b801b801b801b801b801b801b801b801b801b801b801b801b801b801b801b701b701b601b601b601b601b601b601b601b601b601b601b601b601b601b601b601b601b601b601b501b501b501b501b501b501b501b501b501b501b401b401b401b401b401b401b401b401b301b301b301b301b301b301b301b301b301b301b301b301b301b301b301b301b301b301b201b201b201b201b201b201b201b201b201b201b201b201b201b201b201b201b201b201b101b101b101b101b101b101b001b001b001b001b001b001b001b001b001b001b001b001af01af01af01af01af01af01ae01ae01ae01ae01ae01ae01ae01ae01ae01ae01ae01ae01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ad01ac01ac01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01ab01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01aa01a901a901a801a801a801a801a801a801a801a801a801a801a801a801a701a701a601a601a501a501a501a501a501a501a501a501a501a501a501a501a501a501a401a401a401a401a301a301a301a301a301a301a301a301a301a301a301a301a301a301a301a301a301a301a201a201a201a201a201a201a201a201a201a201a201a201a101a101a101a101a101a101a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a0019f019f019f019f019f019f019f019f019f019f019f019f019f019f019f019f019f019f019e019e019e019e019e019e019e019e019d019d019d019d019d019d019d019d019d019d019c019c019c019c019b019b019b019b019b019b019b019b019b019b019b019b019b019b019a019a019a019a019a019a019a019a019a019a019a019a01990199019901990199019901980198019801980197019701970197019701970197019701970197019701970197019701960196019601960196019601960196019601960196019601960196019601960196019601950195019501950195019501950195019501950195019501950195019501950195019501940194019401940194019401940194019401940194019401930193019301930193019301920192019201920192019201920192019201920192019201920192019201920192019201910191019101910190019001900190019001900190019001900190018f018f018f018f018e018e018e018e018e018e018e018e018e018e018e018e018e018e018e018e018d018d018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018b018b018b018b018b018b018b018b018b018b018a018a018a018a018a018a018a018a0189018901880188018801880188018801880188018801880188018801880188018801880187018701870187018701870187018701870187018701870187018701870187018701870186018601860186018601860185018501850185018501850185018501850185018501850184018401840184018401840183018301830183018301830183018301830183018301830182018201820182018201820182018201820182018201820182018201820182018201820181018101800180018001800180018001800180017f017f017f017f017f017f017f017f017e017e017e017e017e017e017e017e017e017e017e017e017e017e017e017e017e017e017d017d017d017d017d017d017d017d017d017d017d017d017d017d017d017d017c017c017b017b017b017b017b017b017b017b017b017b017b017b017b017b017b017b017b017b017a017a017a017a017a017a017a017a017a017a017a017a0179017901790179017901790178017801780178017801780178017801780178017801780177017701770177017601760175017501750175017501750175017501750175017501750175017501750175017501750174017401740174017401740174017401740174017401740174017401740174017401740173017301730173017301730173017301720172017201720172017201720172017201720171017101710171017101710171017101710171017101710171017101710171017101710170017001700170017001700170017001700170016f016f016f016f016f016f016f016f016e016e016e016e016d016d016d016d016c016c016c016c016c016c016c016c016c016c016b016b016b016b016b016b016b016b016b016b016b016b016b016b016b016b016b016b016a016a016a016a016a016a016a016a016a016a016a016a016a016a016a016a016a016a0169016901690169016901690169016901690169016901690169016901690169016901690168016801680168016801680168016801680168016801680168016801680168016801680167016701670167016701670167016701670167016701670167016701660166016501650164016401640164016401640164016401640164016401640164016401630163016301630162016201610161016101610161016101610161016101610161016101610161016101610160016001600160016001600160016001600160015f015f015f015f015e015e015e015e015d015d015d015d015d015d015d015d015d015d015d015d015d015d015c015c015c015c015b015b015b015b015b015b015b015b015b015b015b015b015b015b015b015b015b015b015a015a015a015a015a015a015901590159015901590159015901590159015901590159015801580158015801580158015801580158015801580158015801580158015801580158015701570157015701570157015701570157015701570157015701570157015701570157015601560155015501550155015501550155015501550155015501550155015501550155015401540154015401540154015401540154015401540154015401540154015401540154015301530153015301530153015301530153015301530153015301530152015201510151015001500150015001500150015001500150015001500150015001500150015001500150014f014f014f014f014f014f014e014e014e014e014e014e014e014e014e014e014e014e014d014d014d014d014d014d014d014d014d014d014d014d014c014c014c014c014c014c014b014b014b014b014b014b014b014b014b014b014a014a014a014a014a014a014a014a014901490149014901490149014901490149014901490149014901490149014901490149014801480147014701460146014601460145014501450145014501450145014501450145014401440144014401440144014401440144014401440144014401440144014401440144014301430143014301430143014301430143014301430143014301430143014301430143014201420142014201410141014101410141014101410141014101410141014101410141014001400140014001400140014001400140014001400140014001400140014001400140013f013f013f013f013f013f013f013f013f013f013f013f013e013e013e013e013e013e013d013d013d013d013d013d013d013d013d013d013d013d013d013d013d013d013d013d013c013c013c013c013c013c013c013c013c013c013c013c013c013c013c013c013c013c013b013b013b013b013b013b013b013b013b013b013b013b013b013b013a013a013a013a01390139013901390139013901390139013901390139013901390139013901390139013901380138013801380138013801380138013801380138013801380138013801380138013801370137013601360136013601360136013601360135013501350135013501350135013501340134013401340134013401340134013401340134013401340134013401340134013401330133013301330133013301330133013301330133013301330133013301330133013301320132013201320132013201310131013101310131013101310131013101310131013101300130012f012f012f012f012f012f012f012f012f012f012f012f012f012f012f012f012e012e012e012e012e012e012e012e012e012e012d012d012d012d012d012d012c012c012b012b012a012a012a012a012a012a012a012a012a012a012a012a012a012a012a012a01290129012901290129012901290129012901290129012901290129012901290129012901280128012801280128012801280128012801280128012801280128012801280127012701260126012601260126012601260126012601260126012601260126012601260126012601250125012501250125012501250125012501250125012501250125012501250125012501240124012401240124012401240124012401240124012401230123012301230123012301220122012201220122012201220122012201220122012201220122012201220122012201210121012101210121012101210121012101210121012101210121012101210121012101200120012001200120012001200120011f011f011f011f011f011f011f011f011f011f011e011e011e011e011e011e011e011e011e011e011e011e011e011e011e011e011e011e011d011d011d011d011d011d011d011d011c011c011c011c011c011c011c011c011c011c011b011b011b011b011a011a011a011a011a011a011a011a011a011a011a011a011a011a011901190119011901190119011901190119011901190119011901190119011901190119011801180118011801180118011801180118011801180118011801180118011801180118011701170117011701170117011701170117011701170117011701170117011701170117011601160116011601160116011601160116011601160116011601160116011601150115011401140114011401140114011301130113011301130113011301130112011201110111011001100110011001100110011001100110011001100110011001100110011001100110010f010f010f010f010f010f010f010f010f010f010f010f010f010f010f010f010f010f010e010e010e010e010e010e010e010e010e010e010d010d010d010d010d010d010d010d010c010c010c010c010c010c010c010c010b010b010b010b010b010b010b010b010b010b010a010a010a010a010a010a01090109010901090109010901090109010901090108010801070107010701070107010701060106010601060106010601060106010601060106010601050105010501050105010501050105010501050105010501050105010501050105010501040104010401040104010401040104010401040104010401040104010401040104010401030103010201020102010201020102010201020102010201020102010201020102010201010101010101010101010101010101010101010101010101010101010001000100010000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fe00fe00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fd00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fb00fb00fb00fb00fb00fb00fb00fb00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00f900f900f900f900f900f900f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f800f700f700f700f700f600f600f600f600f600f600f600f600f600f600f600f600f600f600f500f500f500f500f500f500f500f500f400f400f400f400f400f400f400f400f400f400f300f300f300f300f300f300f300f300f300f300f300f300f300f300f300f300f300f300f200f200f200f200f200f200f100f100f100f100f100f100f000f000f000f000f000f000ef00ef00ee00ee00ed00ed00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00eb00eb00eb00eb00eb00eb00eb00eb00eb00eb00eb00eb00ea00ea00ea00ea00ea00ea00e900e900e900e900e900e900e900e900e900e900e900e900e900e900e900e900e900e900e800e800e800e800e800e800e800e800e800e800e800e800e800e800e800e800e800e800e700e700e700e700e700e700e700e700e700e700e700e700e700e700e700e700e700e700e600e600e600e600e600e600e600e600e600e600e600e600e600e600e500e500e500e500e400e400e400e400e400e400e400e400e400e400e400e400e400e400e400e400e400e400e300e300e200e200e200e200e200e200e200e200e200e200e200e200e200e200e200e200e100e100e100e100e100e100e100e100e100e100e000e000e000e000e000e000e000e000df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00df00de00de00de00de00de00de00de00de00de00de00de00de00de00de00de00de00de00de00dd00dd00dd00dd00dd00dd00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00db00db00db00db00db00db00db00db00db00db00da00da00da00da00d900d900d900d900d800d800d800d800d800d800d800d800d800d800d800d800d800d800d800d800d800d800d700d700d600d600d600d600d600d600d600d600d600d600d600d600d600d600d600d600d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d500d400d400d400d400d400d400d400d400d400d400d400d400d400d400d400d400d300d300d200d200d200d200d200d200d200d200d200d200d200d200d200d200d100d100d100d100d000d000d000d000d000d000d000d000cf00cf00cf00cf00cf00cf00cf00cf00cf00cf00ce00ce00ce00ce00ce00ce00ce00ce00ce00ce00ce00ce00cd00cd00cd00cd00cd00cd00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00cb00ca00ca00ca00ca00ca00ca00ca00ca00c900c900c900c900c900c900c900c900c900c900c800c800c800c800c800c800c800c800c700c700c700c700c700c700c700c700c700c700c600c600c600c600c600c600c600c600c600c600c600c600c600c600c600c600c600c600c500c500c500c500c400c400c400c400c400c400c400c400c400c400c400c400c400c400c300c300c300c300c200c200c200c200c200c200c200c200c200c200c200c200c200c200c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c000c000bf00bf00bf00bf00bf00bf00bf00bf00bf00bf00bf00bf00bf00bf00be00be00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bd00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bc00bb00bb00bb00bb00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00ba00b900b900b900b900b900b900b900b900b900b900b900b900b900b900b900b900b900b900b800b800b800b800b800b800b800b800b800b800b700b700b700b700b700b700b700b700b600b600b600b600b600b600b500b500b500b500b500b500b500b500b500b500b500b500b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b400b300b300b300b300b300b300b200b200b200b200b200b200b200b200b200b200b200b200b100b100b100b100b000b000b000b000b000b000b000b000b000b000af00af00af00af00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ae00ad00ad00ac00ac00ac00ac00ac00ac00ac00ac00ac00ac00ab00ab00aa00aa00aa00aa00a900a900a900a900a800a800a800a800a800a800a800a800a800a800a800a800a800a800a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a700a600a600a500a500a500a500a500a500a500a500a500a500a500a500a500a500a500a500a500a500a400a400a400a400a400a400a400a400a400a400a400a400a400a400a400a400a400a400a300a300a300a300a300a300a300a300a300a300a300a300a200a200a200a200a200a200a100a100a100a100a000a000a000a000a000a000a000a000a000a000a000a000a000a0009f009f009f009f009f009f009f009f009f009f009f009f009f009f009f009f009f009f009e009e009d009d009d009d009d009d009c009c009c009c009c009c009c009c009c009c009b009b009b009b009b009b009b009b009b009b009b009b009b009b009b009b009b009b009a009a009a009a009a009a009a009a009a009a009a009a009a009a009a009a009a009a00990099009900990098009800980098009800980098009800970097009700970097009700960096009600960096009600960096009600960096009600960096009600960096009600950095009500950095009500940094009400940094009400940094009400940094009400930093009200920092009200920092009200920092009200920092009200920092009200910091009100910091009100910091009100910091009100910091009100910091009100900090009000900090009000900090009000900090009000900090008f008f008f008f008e008e008d008d008d008d008d008d008d008d008d008d008d008d008d008d008d008d008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008c008b008b008b008b008b008b008b008b008b008b008a008a008a008a008a008a008a008a00890089008900890089008900890089008900890089008900890089008900890089008900880088008800880087008700870087008700870087008700870087008700870087008700860086008600860086008600850085008500850084008400840084008400840084008400830083008300830083008300830083008300830083008300830083008300830083008300820082008200820082008200820082008200820082008200820082008200820082008200810081008000800080008000800080007f007f007f007f007f007f007f007f007f007f007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007e007d007d007d007d007d007d007d007d007d007d007c007c007c007c007c007c007b007b007a007a007a007a007a007a007a007a007a007a007a007a007a007a007a007a007a007a007900790079007900790079007900790079007900790079007900790079007900790079007800780078007800780078007800780078007800780078007700770077007700770077007600760076007600760076007600760076007600760076007600760076007600760076007500750075007500750075007500750075007500750075007500750075007500750075007400740074007400740074007400740073007300730073007300730073007300730073007200720072007200720072007200720072007200720072007200720072007200720072007100710071007100710071007100710071007100710071007100710070007000700070006f006f006f006f006e006e006e006e006e006e006e006e006e006e006e006e006e006e006d006d006d006d006d006d006d006d006d006d006d006d006d006d006d006d006d006d006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006c006b006b006a006a006a006a006a006a006a006a006a006a006a006a006a006a006a006a006a006a006900690069006900690069006900690069006900690069006900690069006900690069006800680068006800680068006700670067006700670067006700670066006600660066006500650065006500650065006500650065006500650065006500650065006500650065006400640064006400640064006400640064006400640064006400640064006400640064006300630063006300630063006200620062006200610061006100610061006100610061006000600060006000600060006000600060006000600060006000600060006000600060005f005f005f005f005f005f005f005f005f005f005f005f005f005f005f005f005f005f005e005e005e005e005e005e005d005d005d005d005d005d005d005d005d005d005d005d005c005c005b005b005b005b005b005b005b005b005b005b005b005b005b005b005b005b005a005a005a005a005a005a005a005a005a005a005a005a005a005a00590059005900590058005800570057005700570057005700570057005700570057005700570057005700570056005600560056005600560056005600560056005600560056005600560056005600560055005500550055005500550055005500550055005500550055005500550055005400540053005300530053005300530052005200520052005200520052005200520052005200520051005100510051005100510051005100500050004f004f004f004f004e004e004e004e004d004d004d004d004c004c004c004c004c004c004c004c004b004b004b004b004b004b004a004a004a004a004a004a004a004a004a004a004a004a004a004a004a004a004a004a004900490049004900490049004900490049004900490049004900490049004900490049004800480048004800480048004800480047004700470047004700470047004700470047004600460046004600460046004600460046004600460046004600460046004600460046004500450045004500450045004500450045004500450045004400440044004400440044004300430043004300420042004200420042004200420042004200420042004200420042004100410041004100410041004100410041004100410041004100410041004100410041004000400040004000400040004000400040004000400040004000400040004000400040003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003e003e003e003e003e003e003e003e003e003e003e003e003e003e003e003e003e003e003d003d003c003c003c003c003c003c003c003c003c003c003c003c003b003b003b003b003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a003a00390039003800380038003800380038003800380038003800380038003800380038003800380038003700370037003700370037003700370037003700360036003600360036003600360036003500350035003500350035003500350035003500350035003500350035003500350035003400340034003400340034003400340034003400330033003300330033003300330033003200320031003100310031003000300030003000300030003000300030003000300030002f002f002f002f002f002f002e002e002e002e002e002e002e002e002e002e002e002e002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002c002c002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002b002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a002a00290029002900290029002900290029002900290029002900290029002900290028002800270027002700270027002700270027002700270027002700270027002700270027002700260026002600260026002600260026002600260026002600260026002600260026002600250025002500250025002500250025002500250025002500240024002400240024002400230023002300230023002300220022002100210021002100210021002100210021002100200020002000200020002000200020001f001f001f001f001f001f001f001f001f001f001e001e001e001e001e001e001e001e001d001d001d001d001d001d001d001d001d001d001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001c001b001b001b001b001b001b001b001b001a001a001a001a001a001a001a001a001a001a00190019001900190018001800180018001800180018001800180018001800180018001800170017001700170017001700170017001700170017001700170017001700170016001600150015001500150015001500150015001500150015001500150015001500150015001500140014001400140014001400140014001400140014001400140014001400140014001400130013001300130013001300130013001300130013001300130013001300130013001300120012001200120012001200120012001200120012001200120012001100110011001100100010000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000e000e000e000e000e000e000d000d000d000d000d000d000d000d000d000d000d000d000c000c000c000c000c000c000c000c000c000c000b000b000b000b000a000a000a000a0009000900090009000900090009000900090009000900090009000900090009000900090008000800080008000800080008000800080008000800080008000800080008000800080007000700070007000700070006000600060006000600060006000600060006000600060005000500050005000500050005000500050005000500050005000500040004000400040003000300030003000300030003000300030003000300030003000300030003000300030002000200010001000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000

def fU (d : ℕ) : ℕ := if 638 ≤ d ∧ d ≤ 2000 then packedGet uCode (d-638) else 50+d/10
def fL (d : ℕ) : ℕ := if 638 ≤ d ∧ d ≤ 2000 then packedGet lCode (d-638) else 100+d/5
def fA (d p : ℕ) : ℕ := packedGet aCode (2*(d-638)+p)
def fB (w p : ℕ) : ℕ := packedGet bCode (2*w+p)
def fG (w p : ℕ) : ℕ := packedGet gCode (2*w+p)
def fPref (i : ℕ) : ℕ := packedGet prefCode i
def badOdd (i : ℕ) : Prop := i%2 = 1 ∧ i.minSqFac ≠ none
instance (i : ℕ) : Decidable (badOdd i) := inferInstanceAs (Decidable (_ ∧ _))

def preCheck (i : ℕ) : Prop :=
  fPref (i+1) = fPref i+(if badOdd i then 1 else 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pre_test : ∀ i : Fin 20, preCheck i.val := by
  unfold preCheck
  decide +kernel

end A077223

namespace A077223

def intervalCount (lo hi : ℕ) : ℕ := fPref (hi+1)-fPref lo

def posLo (d : ℕ) : ℕ := (d+1-fU (d+1))+(d-fU d)
def posHi (d : ℕ) : ℕ := (d+2+fL (d+2))+(d+1+fL (d+1))

def lagLo (d w : ℕ) : ℕ := fA d (w%2)+w
def lagHi (w : ℕ) : ℕ := fB w (w%2)+w

def lagCheck (d w : ℕ) : Prop :=
  fG w (w%2) < d ∨
    (lagLo d w ≤ lagHi w ∧ lagHi w ≤ 7000 ∧ intervalCount (lagLo d w) (lagHi w) ≤ (w-d)/2)

instance (d w : ℕ) : Decidable (lagCheck d w) := by unfold lagCheck; infer_instance

def stepCheck (d : ℕ) : Prop :=
  d+1+fL (d+1) ≤ 3000 ∧ posLo d ≤ posHi d ∧ posHi d ≤ 7000 ∧
  intervalCount (posLo d) (posHi d) ≤ fU d/2 ∧
  (∀ w : Fin (d+1+fL (d+1)+1-(d+fL d+1)), lagCheck d (d+fL d+1+w.val))

instance (d : ℕ) : Decidable (stepCheck d) := by unfold stepCheck; infer_instance

def allCheck (i : ℕ) : Prop :=
  (i ≤ 7000 → preCheck i) ∧
  (638 ≤ i ∧ i ≤ 4002 → fU i < i ∧ fL i ≤ 1000) ∧
  (639 ≤ i ∧ i ≤ 4000 → fU i+639 ≤ i) ∧
  (638 ≤ i ∧ i ≤ 4000 → fA i (i%2) ≤ i+1-fU (i+1)) ∧
  (638 ≤ i ∧ i < 4000 → ∀ p : Fin 2, fA i p.val ≤ fA (i+1) p.val) ∧
  (638 ≤ i ∧ i ≤ 4000 ∧ i-fU i+1 ≤ 3000 →
     i ≤ fG (i-fU i+1) (i%2) ∧ i+2+fL (i+2) ≤ fB (i-fU i+1) (i%2)) ∧
  (i < 3000 → ∀ p : Fin 2, fG i p.val ≤ fG (i+1) p.val ∧ fB i p.val ≤ fB (i+1) p.val) ∧
  (638 ≤ i ∧ i ≤ 2000 → stepCheck i)

instance (i : ℕ) : Decidable (preCheck i) := by unfold preCheck; infer_instance
instance (i : ℕ) : Decidable (allCheck i) := by unfold allCheck; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma block_test : ∀ j : Fin 25, allCheck (1975+j.val) := by
  decide +kernel


end A077223

namespace A077223

section Checked
variable (hcheck : ∀ i : ℕ, i ≤ 7000 → allCheck i)
include hcheck

lemma pref_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 7001) :
    fPref a ≤ fPref b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    rw [he]
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
    · have hprev := ih (by omega) (by omega)
      have hh := (hcheck b (by omega)).1 (by omega)
      unfold preCheck at hh
      exact hprev.trans (by omega)

lemma pref_strict (a b : ℕ) (hab : a < b) (hb : b ≤ 7001) (ha : badOdd a) :
    fPref a < fPref b := by
  have h := (hcheck a (by omega)).1 (by omega)
  unfold preCheck at h
  rw [if_pos ha] at h
  have hle := pref_mono hcheck (a+1) b (by omega) hb
  omega

lemma bad_offset (k z : ℕ) (hk : GoodCenter k) (hz : z < 2*k)
    (hodd : z%2 = 1) (hbad : ¬Squarefree z) (hmax : 2*k-z ≤ 7000) :
    badOdd (2*k-z) := by
  let s : ℤ := (z:ℤ)-2*(k:ℤ)
  have hsa : s.natAbs = 2*k-z := by dsimp [s]; omega
  have hso : s%2 = 1 := by dsimp [s]; omega
  have hsz : (2*(k:ℤ)+s).toNat = z := by dsimp [s]; omega
  have hmax' : s.natAbs ≤ 1500000 := by rw [hsa]; omega
  have hh := hk.2.1 s hso hmax'
  rw [hsz,hsa] at hh
  have hbad' : ¬Squarefree (2*k-z) := fun h => hbad (hh.mpr h)
  rw [Nat.squarefree_iff_minSqFac] at hbad'
  exact ⟨by omega,hbad'⟩

lemma certified_interval_count (k lo hi : ℕ) (hk : GoodCenter k) (hhi : hi ≤ 7000)
    (xs : List ℕ) (hd : xs.Nodup)
    (hx : ∀ z ∈ xs, z < 2*k ∧ lo ≤ 2*k-z ∧ 2*k-z ≤ hi ∧ z%2 = 1 ∧ ¬Squarefree z) :
    xs.length ≤ intervalCount lo hi := by
  classical
  let X := xs.toFinset
  let f := fun z : ℕ=>fPref (2*k-z)
  have hcard : X.card ≤ (Finset.Ico (fPref lo) (fPref (hi+1))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      change z ∈ X at hz
      obtain ⟨hzlt,hlo,hhi',hodd,hbad⟩ := hx z (List.mem_toFinset.mp hz)
      have hb := bad_offset hcheck k z hk hzlt hodd hbad (by omega)
      exact Finset.mem_Ico.mpr ⟨pref_mono hcheck lo (2*k-z) hlo (by omega),
        pref_strict hcheck (2*k-z) (hi+1) (by omega) (by omega) hb⟩
    · intro z hz w hw he
      change z ∈ X at hz
      change w ∈ X at hw
      obtain ⟨hzt,_,hzh,hzo,hzb⟩ := hx z (List.mem_toFinset.mp hz)
      obtain ⟨hwt,_,hwh,hwo,hwb⟩ := hx w (List.mem_toFinset.mp hw)
      change fPref (2*k-z) = fPref (2*k-w) at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have hbadw := bad_offset hcheck k w hk hwt hwo hwb (by omega)
        have hp := pref_strict hcheck (2*k-w) (2*k-z) (by omega) (by omega) hbadw
        omega
      · have hbadz := bad_offset hcheck k z hk hzt hzo hzb (by omega)
        have hp := pref_strict hcheck (2*k-z) (2*k-w) (by omega) (by omega) hbadz
        omega
  have hxcard := List.toFinset_card_of_nodup hd
  change X.card = xs.length at hxcard
  rw [hxcard,Nat.card_Ico] at hcard
  exact hcard

lemma fA_mono (d e p : ℕ) (hd : 638 ≤ d) (hde : d ≤ e) (he : e ≤ 4000) (hp : p < 2) :
    fA d p ≤ fA e p := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : d = e+1
    · rw [h]
    · have hprev := ih (by omega) (by omega)
      have hh := (hcheck e (by omega)).2.2.2.2.1 ⟨by omega,by omega⟩ ⟨p,hp⟩
      exact hprev.trans hh

lemma fGB_mono (w0 w p : ℕ) (hw : w0 ≤ w) (hw3 : w ≤ 3000) (hp : p < 2) :
    fG w0 p ≤ fG w p ∧ fB w0 p ≤ fB w p := by
  induction w with
  | zero =>
    have he : w0 = 0 := by omega
    rw [he]
    exact ⟨le_rfl,le_rfl⟩
  | succ w ih =>
    by_cases h : w0 = w+1
    · rw [h]
      exact ⟨le_rfl,le_rfl⟩
    · have hprev := ih (by omega) (by omega)
      have hh := (hcheck w (by omega)).2.2.2.2.2.2.1 (by omega) ⟨p,hp⟩
      exact ⟨hprev.1.trans hh.1,hprev.2.trans hh.2⟩

lemma fU_lt (d : ℕ) (hd : 638 ≤ d) (hD : d ≤ 4002) : fU d < d :=
  ((hcheck d (by omega)).2.1 ⟨hd,hD⟩).1

lemma fL_small (d : ℕ) (hd : 638 ≤ d) (hD : d ≤ 4002) : fL d ≤ 1000 :=
  ((hcheck d (by omega)).2.1 ⟨hd,hD⟩).2

lemma fU_reset_prev (d : ℕ) (hd : 639 ≤ d) (hD : d ≤ 4000) : fU d+639 ≤ d :=
  (hcheck d (by omega)).2.2.1 ⟨hd,hD⟩

lemma fA_bound (d e p : ℕ) (hd : 638 ≤ d) (hde : d ≤ e) (he : e ≤ 4000)
    (hp : e%2 = p) :
    fA d p ≤ e+1-fU (e+1) := by
  have hm := fA_mono hcheck d e p hd hde he (by omega)
  have hh := (hcheck e (by omega)).2.2.2.1 ⟨by omega,he⟩
  rw [hp] at hh
  exact hm.trans hh

lemma fGB_bound (e w p : ℕ) (he : 638 ≤ e) (he4 : e ≤ 4000) (hw : w ≤ 3000)
    (hU : e-fU e+1 ≤ w) (hp : e%2 = p) :
    e ≤ fG w p ∧ e+2+fL (e+2) ≤ fB w p := by
  have hh := (hcheck e (by omega)).2.2.2.2.2.1 ⟨he,he4,by omega⟩
  rw [hp] at hh
  have hm := fGB_mono hcheck (e-fU e+1) w p hU hw (by omega)
  exact ⟨hh.1.trans hm.1,hh.2.trans hm.2⟩

end Checked

def certU (k n : ℕ) : ℕ :=
  if n < k-500000 then E k n else if n < k-2000 then locU k n else fU (k-n)
def certL (k n : ℕ) : ℕ :=
  if n < k-500000 then E k n else if n < k-2000 then locL k n else fL (k-n)

lemma cert_earlier (k n : ℕ) (hk : 2000000 ≤ k) (hn : n < k-2000) :
    certU k n ≤ locU k n ∧ certL k n ≤ locL k n := by
  unfold certU certL
  rw [if_pos hn,if_pos hn]
  by_cases h : n < k-500000
  · rw [if_pos h,if_pos h]
    simp only [E,locU,locL]
    omega
  · rw [if_neg h,if_neg h]
    exact ⟨le_rfl,le_rfl⟩

set_option maxRecDepth 6000 in
lemma cert_at_offset (k n d : ℕ) (hk : 2000000 ≤ k) (hnd : n+d = k)
    (hd : 638 ≤ d) (hD : d ≤ 4002) :
    certU k n = fU d ∧ certL k n = fL d := by
  have hlo : ¬n < k-500000 := by omega
  have hdn : k-n = d := by omega
  by_cases h : d ≤ 2000
  · have hh : ¬n < k-2000 := by omega
    simp [certU,certL,hlo,hh,hdn]
  · have hh : n < k-2000 := by omega
    have hf : ¬(638 ≤ d ∧ d ≤ 2000) := by omega
    simp [certU,certL,hlo,hh,hdn,fU,fL,hf,locU,locL]


end A077223

namespace A077223

lemma earliest_range (k j m w U : ℕ) (hj : j ≤ k)
    (hw : m+w = k) (hw3 : w ≤ 3000)
    (hu : U ≤ 50+(k-j)/10) (hm : m < j+U) :
    k-j ≤ 4000 := by omega

lemma fine_pos_arith (k n d x m u u1 l1 l2 : ℕ)
    (hnd : n+d = k) (hd : 638 ≤ d) (hu : u < d) (hu1 : u1 < d+1)
    (hxlo : n-2 ≤ x+l2) (hxhi : x ≤ n-1+u1)
    (hmlo : n-1 ≤ m+l1) (hmhi : m ≤ n+u) (hn : 2 ≤ n) :
    x+m < 2*k ∧ (d+1-u1)+(d-u) ≤ 2*k-(x+m) ∧
      2*k-(x+m) ≤ (d+2+l2)+(d+1+l1) := by
  omega

lemma fine_lag_arith (k j m x e w u1 l2 A B : ℕ)
    (hje : j+e = k) (hmw : m+w = k) (hj : 2 ≤ j)
    (hu1 : u1 < e+1)
    (hA : A ≤ e+1-u1) (hB : e+2+l2 ≤ B)
    (hxlo : j-2 ≤ x+l2) (hxhi : x ≤ j-1+u1) (hw : 1 ≤ w) :
    x+m < 2*k ∧ A+w ≤ 2*k-(x+m) ∧ 2*k-(x+m) ≤ B+w := by
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem fine_valid (hcheck : ∀ i : ℕ, i ≤ 7000 → allCheck i)
    (k n : ℕ) (hk : GoodCenter k) (hnlo : k-2000 ≤ n) (hnhi : n ≤ k-638) :
    ValidAt (certU k) (certL k) n := by
  let d := k-n
  have hklo := hk.1
  have hd : 638 ≤ d := by dsimp [d]; omega
  have hd2 : d ≤ 2000 := by dsimp [d]; omega
  have hnd : n+d = k := by dsimp [d]; omega
  have hn2 : 2 ≤ n := by omega
  have hc := cert_at_offset k n d hklo hnd hd (by omega)
  have hc1 := cert_at_offset k (n-1) (d+1) hklo (by omega) (by omega) (by omega)
  have hc2 := cert_at_offset k (n-2) (d+2) hklo (by omega) (by omega) (by omega)
  have hu := fU_lt hcheck d hd (by omega)
  have hu1 := fU_lt hcheck (d+1) (by omega) (by omega)
  have hs := (hcheck d (by omega)).2.2.2.2.2.2.2 ⟨hd,hd2⟩
  unfold stepCheck at hs
  obtain ⟨h3000,hposlt,hposhi,hposcount,hlag⟩ := hs
  constructor
  · intro x hx hxpar hxlo hxhi xs hnodup hxs
    rw [hc2.2] at hxlo
    rw [hc1.1] at hxhi
    have hcount := certified_interval_count hcheck k (posLo d) (posHi d) hk hposhi xs hnodup (by
      intro z hz
      obtain ⟨m,hm,hup,hlo,rfl,hodd,hbad⟩ := hxs z hz
      rw [hc.1] at hup
      rw [hc1.2] at hlo
      obtain ⟨hlt,hlow,hhigh⟩ := fine_pos_arith k n d x m (fU d) (fU (d+1))
         (fL (d+1)) (fL (d+2)) hnd hd hu hu1 hxlo hxhi hlo hup hn2
      exact ⟨hlt,hlow,hhigh,hodd,hbad⟩)
    rw [hc.1]
    exact hcount.trans hposcount
  · intro m hm hmlo hmlag xs hnodup hxs
    rw [hc1.2] at hmlo
    rw [hc.2] at hmlag
    let w := k-m
    have hmK : m < k := by omega
    have hmw : m+w = k := by dsimp [w]; omega
    have hwlo : d+fL d+1 ≤ w := by omega
    have hwhi : w ≤ d+1+fL (d+1) := by omega
    have hw3 : w ≤ 3000 := hwhi.trans h3000
    have hwpos : 1 ≤ w := by omega
    have hfin : w-(d+fL d+1) < d+1+fL (d+1)+1-(d+fL d+1) := by omega
    have hlagw := hlag ⟨w-(d+fL d+1),hfin⟩
    have heqw : d+fL d+1+(w-(d+fL d+1)) = w := by omega
    change lagCheck d (d+fL d+1+(w-(d+fL d+1))) at hlagw
    rw [heqw] at hlagw
    have hW : ∀ z ∈ xs, d ≤ fG w (w%2) ∧ z < 2*k ∧
        lagLo d w ≤ 2*k-z ∧ 2*k-z ≤ lagHi w ∧ z%2 = 1 ∧ ¬Squarefree z := by
      intro z hz
      obtain ⟨j,x,hj2,hjn,hjp,hjup,hxlo,hxhi,rfl,hodd,hbad⟩ := hxs z hz
      let e := k-j
      have hje : j+e = k := by dsimp [e]; omega
      have hde : d ≤ e := by omega
      have he4 : e ≤ 4000 := by
        by_contra! hgt
        have hjear : j < k-2000 := by omega
        have hU := (cert_earlier k j hklo hjear).1
        change certU k j ≤ 50+(k-j)/10 at hU
        have he := earliest_range k j m w (certU k j) (by omega) hmw hw3 hU hjup
        exact (not_le_of_gt hgt) he
      have he638 : 638 ≤ e := hd.trans hde
      have hec := cert_at_offset k j e hklo hje he638 (by omega)
      have hec1 := cert_at_offset k (j-1) (e+1) hklo (by omega) (by omega) (by omega)
      have hec2 := cert_at_offset k (j-2) (e+2) hklo (by omega) (by omega) (by omega)
      rw [hec.1] at hjup
      rw [hec1.1] at hxhi
      rw [hec2.2] at hxlo
      have hpar : e%2 = w%2 := by omega
      have hth : e-fU e+1 ≤ w := by omega
      have hGB := fGB_bound hcheck e w (w%2) he638 he4 hw3 hth hpar
      have hA := fA_bound hcheck d e (w%2) hd hde he4 hpar
      have heU := fU_lt hcheck (e+1) (by omega) (by omega)
      obtain ⟨hlt,hlo,hhi⟩ := fine_lag_arith k j m x e w (fU (e+1)) (fL (e+2))
        (fA d (w%2)) (fB w (w%2)) hje hmw hj2 heU hA hGB.2 hxlo hxhi hwpos
      exact ⟨hde.trans hGB.1,hlt,hlo,hhi,hodd,hbad⟩
    unfold lagCheck at hlagw
    rcases hlagw with hsmall | ⟨hlohi,hhi,hcount⟩
    · cases xs with
      | nil => simp
      | cons z zs =>
        have hh := (hW z (by simp)).1
        omega
    · have hlen := certified_interval_count hcheck k (lagLo d w) (lagHi w) hk hhi xs hnodup
        (fun z hz => (hW z hz).2)
      have hwd : w-d = n-m := by omega
      rw [hwd] at hcount
      exact hlen.trans hcount


end A077223

namespace A077223

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem all_bounds (hcheck : ∀ i:ℕ, i ≤ 7000 → allCheck i)
    (k : ℕ) (hk : GoodCenter k) :
    ∀ n ≤ k-638, BoundAt (certU k) (certL k) n := by
  have hklo := hk.1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnK
    by_cases hfar : n < k-500000
    · have hh := far_envelope k hk n (by omega)
      unfold BoundAt certU certL
      rw [if_pos hfar,if_pos hfar]
      exact hh
    · have hn2 : 2 ≤ n := by omega
      apply valid_step (certU k) (certL k) n hn2
      · intro j hj
        exact ih j hj (by omega)
      · by_cases hcoarse : n < k-2000
        · have hU : ∀ j ≤ n, certU k j ≤ locU k j := by
            intro j hj
            exact (cert_earlier k j hklo (by omega)).1
          have hL : ∀ j ≤ n, certL k j ≤ locL k j := by
            intro j hj
            exact (cert_earlier k j hklo (by omega)).2
          have hUn : certU k n = locU k n := by simp [certU,hfar,hcoarse]
          have hLn : certL k n = locL k n := by simp [certL,hfar,hcoarse]
          exact local_coarse_valid k n hk (by omega) hcoarse (certU k) (certL k) hU hL hUn hLn
        · exact fine_valid hcheck k n hk (by omega) hnK

lemma fU_reset : fU 638 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem reset_from_checked (hcheck : ∀ i:ℕ, i ≤ 7000 → allCheck i)
    (k : ℕ) (hk : GoodCenter k) :
    (∀ m, m ∈ terms (k-639) ↔ 1 ≤ m ∧ m ≤ k-638) ∧
    (terms (k-639)).getLast! = k-638 := by
  have hklo := hk.1
  let K := k-638
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hnK : K-1 = k-639 := by dsimp [K]; omega
  have hbound := all_bounds hcheck k hk
  have hcur := (hbound K (by rfl)).1 hK
  have hc := cert_at_offset k K 638 hklo (by dsimp [K]; omega) (by decide) (by decide)
  rw [hc.1,fU_reset] at hcur
  have hprev : ∀ i, 1 ≤ i → i < K → a i ≤ K-1 := by
    intro i hi hiK
    have hub := (hbound i (by omega)).1 hi
    let d := k-i
    have hd : i+d = k := by dsimp [d]; omega
    have hdlo : 639 ≤ d := by dsimp [K,d] at *; omega
    by_cases hdhi : d ≤ 4000
    · have hc' := cert_at_offset k i d hklo hd (by omega) (by omega)
      rw [hc'.1] at hub
      have hf := fU_reset_prev hcheck d hdlo hdhi
      dsimp [K]
      omega
    · have he := (cert_earlier k i hklo (by dsimp [d] at hdhi; omega)).1
      change certU k i ≤ 50+(k-i)/10 at he
      dsimp [K,d] at *
      omega
  have hclean := clean_from_upper K hK (by omega) hprev
  rw [hnK] at hclean
  exact hclean

set_option maxRecDepth 8000 in
/-- Full target conditional solely on the finite table checker. The
arithmetic existence theorem is already unconditionally verified. -/
theorem solution_from_checked (hcheck : ∀ i:ℕ, i ≤ 7000 → allCheck i) : Goal := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k,hkN,hk⟩ := good_centers_infinite (N+634)
  have hklo := hk.1
  obtain ⟨hmem,hlast⟩ := reset_from_checked hcheck k hk
  have htr := trace_sound k hk hmem hlast
  have he : ∀ t < 8, a (k-634+t) = k-634+t := by
    intro t ht
    have hh := htr (4+t) (by omega)
    rw [trace_final t ht] at hh
    have eq : k-638+(4+t) = k-634+t := by omega
    rw [eq] at hh
    exact hh
  have he0 : a (k-634) = k-634 := by
    have h := he 0 (by decide)
    simpa only [Nat.add_zero] using h
  refine ⟨k-634,?_,by omega⟩
  change 1 ≤ k-634 ∧ ∀ t < 8, a (k-634+t) = a (k-634)+t
  refine ⟨by omega,?_⟩
  intro t ht
  rw [he0]
  exact he t ht


end A077223

namespace A077223

lemma terms_agree (j : ℕ) : terms j = OMA.S_oeis_a077223.terms j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [terms, OMA.S_oeis_a077223.terms, ih]

lemma a_agree (n : ℕ) : a n = OMA.S_oeis_a077223.a n := by
  unfold a OMA.S_oeis_a077223.a
  rw [terms_agree]

theorem exact_target_from_checked
    (hcheck : ∀ i:ℕ, i ≤ 7000 → allCheck i) : type_of% @OMA.S_oeis_a077223.main := by
  have h := solution_from_checked hcheck
  unfold Goal at h
  simpa only [a_agree] using h


end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_0 : ∀ j : Fin 25, allCheck (0+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_1 : ∀ j : Fin 25, allCheck (25+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_2 : ∀ j : Fin 25, allCheck (50+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_3 : ∀ j : Fin 25, allCheck (75+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_4 : ∀ j : Fin 25, allCheck (100+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_5 : ∀ j : Fin 25, allCheck (125+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_6 : ∀ j : Fin 25, allCheck (150+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_7 : ∀ j : Fin 25, allCheck (175+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_8 : ∀ j : Fin 25, allCheck (200+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_9 : ∀ j : Fin 25, allCheck (225+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_10 : ∀ j : Fin 25, allCheck (250+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_11 : ∀ j : Fin 25, allCheck (275+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_12 : ∀ j : Fin 25, allCheck (300+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_13 : ∀ j : Fin 25, allCheck (325+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_14 : ∀ j : Fin 25, allCheck (350+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_15 : ∀ j : Fin 25, allCheck (375+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_16 : ∀ j : Fin 25, allCheck (400+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_17 : ∀ j : Fin 25, allCheck (425+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_18 : ∀ j : Fin 25, allCheck (450+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_19 : ∀ j : Fin 25, allCheck (475+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_20 : ∀ j : Fin 25, allCheck (500+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_21 : ∀ j : Fin 25, allCheck (525+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_22 : ∀ j : Fin 25, allCheck (550+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_23 : ∀ j : Fin 25, allCheck (575+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_24 : ∀ j : Fin 25, allCheck (600+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_25 : ∀ j : Fin 25, allCheck (625+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_26 : ∀ j : Fin 25, allCheck (650+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_27 : ∀ j : Fin 25, allCheck (675+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_28 : ∀ j : Fin 25, allCheck (700+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_29 : ∀ j : Fin 25, allCheck (725+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_30 : ∀ j : Fin 25, allCheck (750+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_31 : ∀ j : Fin 25, allCheck (775+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_32 : ∀ j : Fin 25, allCheck (800+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_33 : ∀ j : Fin 25, allCheck (825+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_34 : ∀ j : Fin 25, allCheck (850+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_35 : ∀ j : Fin 25, allCheck (875+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_36 : ∀ j : Fin 25, allCheck (900+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_37 : ∀ j : Fin 25, allCheck (925+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_38 : ∀ j : Fin 25, allCheck (950+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_39 : ∀ j : Fin 25, allCheck (975+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_40 : ∀ j : Fin 25, allCheck (1000+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_41 : ∀ j : Fin 25, allCheck (1025+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_42 : ∀ j : Fin 25, allCheck (1050+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_43 : ∀ j : Fin 25, allCheck (1075+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_44 : ∀ j : Fin 25, allCheck (1100+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_45 : ∀ j : Fin 25, allCheck (1125+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_46 : ∀ j : Fin 25, allCheck (1150+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_47 : ∀ j : Fin 25, allCheck (1175+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_48 : ∀ j : Fin 25, allCheck (1200+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_49 : ∀ j : Fin 25, allCheck (1225+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_50 : ∀ j : Fin 25, allCheck (1250+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_51 : ∀ j : Fin 25, allCheck (1275+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_52 : ∀ j : Fin 25, allCheck (1300+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_53 : ∀ j : Fin 25, allCheck (1325+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_54 : ∀ j : Fin 25, allCheck (1350+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_55 : ∀ j : Fin 25, allCheck (1375+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_56 : ∀ j : Fin 25, allCheck (1400+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_57 : ∀ j : Fin 25, allCheck (1425+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_58 : ∀ j : Fin 25, allCheck (1450+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_59 : ∀ j : Fin 25, allCheck (1475+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_60 : ∀ j : Fin 25, allCheck (1500+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_61 : ∀ j : Fin 25, allCheck (1525+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_62 : ∀ j : Fin 25, allCheck (1550+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_63 : ∀ j : Fin 25, allCheck (1575+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_64 : ∀ j : Fin 25, allCheck (1600+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_65 : ∀ j : Fin 25, allCheck (1625+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_66 : ∀ j : Fin 25, allCheck (1650+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_67 : ∀ j : Fin 25, allCheck (1675+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_68 : ∀ j : Fin 25, allCheck (1700+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_69 : ∀ j : Fin 25, allCheck (1725+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_70 : ∀ j : Fin 25, allCheck (1750+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_71 : ∀ j : Fin 25, allCheck (1775+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_72 : ∀ j : Fin 25, allCheck (1800+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_73 : ∀ j : Fin 25, allCheck (1825+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_74 : ∀ j : Fin 25, allCheck (1850+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_75 : ∀ j : Fin 25, allCheck (1875+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_76 : ∀ j : Fin 25, allCheck (1900+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_77 : ∀ j : Fin 25, allCheck (1925+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_78 : ∀ j : Fin 25, allCheck (1950+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_79 : ∀ j : Fin 25, allCheck (1975+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_80 : ∀ j : Fin 25, allCheck (2000+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_81 : ∀ j : Fin 25, allCheck (2025+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_82 : ∀ j : Fin 25, allCheck (2050+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_83 : ∀ j : Fin 25, allCheck (2075+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_84 : ∀ j : Fin 25, allCheck (2100+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_85 : ∀ j : Fin 25, allCheck (2125+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_86 : ∀ j : Fin 25, allCheck (2150+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_87 : ∀ j : Fin 25, allCheck (2175+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_88 : ∀ j : Fin 25, allCheck (2200+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_89 : ∀ j : Fin 25, allCheck (2225+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_90 : ∀ j : Fin 25, allCheck (2250+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_91 : ∀ j : Fin 25, allCheck (2275+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_92 : ∀ j : Fin 25, allCheck (2300+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_93 : ∀ j : Fin 25, allCheck (2325+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_94 : ∀ j : Fin 25, allCheck (2350+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_95 : ∀ j : Fin 25, allCheck (2375+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_96 : ∀ j : Fin 25, allCheck (2400+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_97 : ∀ j : Fin 25, allCheck (2425+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_98 : ∀ j : Fin 25, allCheck (2450+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_99 : ∀ j : Fin 25, allCheck (2475+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_100 : ∀ j : Fin 25, allCheck (2500+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_101 : ∀ j : Fin 25, allCheck (2525+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_102 : ∀ j : Fin 25, allCheck (2550+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_103 : ∀ j : Fin 25, allCheck (2575+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_104 : ∀ j : Fin 25, allCheck (2600+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_105 : ∀ j : Fin 25, allCheck (2625+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_106 : ∀ j : Fin 25, allCheck (2650+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_107 : ∀ j : Fin 25, allCheck (2675+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_108 : ∀ j : Fin 25, allCheck (2700+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_109 : ∀ j : Fin 25, allCheck (2725+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_110 : ∀ j : Fin 25, allCheck (2750+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_111 : ∀ j : Fin 25, allCheck (2775+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_112 : ∀ j : Fin 25, allCheck (2800+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_113 : ∀ j : Fin 25, allCheck (2825+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_114 : ∀ j : Fin 25, allCheck (2850+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_115 : ∀ j : Fin 25, allCheck (2875+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_116 : ∀ j : Fin 25, allCheck (2900+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_117 : ∀ j : Fin 25, allCheck (2925+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_118 : ∀ j : Fin 25, allCheck (2950+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_119 : ∀ j : Fin 25, allCheck (2975+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_120 : ∀ j : Fin 25, allCheck (3000+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_121 : ∀ j : Fin 25, allCheck (3025+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_122 : ∀ j : Fin 25, allCheck (3050+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_123 : ∀ j : Fin 25, allCheck (3075+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_124 : ∀ j : Fin 25, allCheck (3100+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_125 : ∀ j : Fin 25, allCheck (3125+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_126 : ∀ j : Fin 25, allCheck (3150+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_127 : ∀ j : Fin 25, allCheck (3175+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_128 : ∀ j : Fin 25, allCheck (3200+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_129 : ∀ j : Fin 25, allCheck (3225+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_130 : ∀ j : Fin 25, allCheck (3250+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_131 : ∀ j : Fin 25, allCheck (3275+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_132 : ∀ j : Fin 25, allCheck (3300+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_133 : ∀ j : Fin 25, allCheck (3325+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_134 : ∀ j : Fin 25, allCheck (3350+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_135 : ∀ j : Fin 25, allCheck (3375+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_136 : ∀ j : Fin 25, allCheck (3400+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_137 : ∀ j : Fin 25, allCheck (3425+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_138 : ∀ j : Fin 25, allCheck (3450+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_139 : ∀ j : Fin 25, allCheck (3475+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_140 : ∀ j : Fin 25, allCheck (3500+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_141 : ∀ j : Fin 25, allCheck (3525+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_142 : ∀ j : Fin 25, allCheck (3550+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_143 : ∀ j : Fin 25, allCheck (3575+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_144 : ∀ j : Fin 25, allCheck (3600+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_145 : ∀ j : Fin 25, allCheck (3625+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_146 : ∀ j : Fin 25, allCheck (3650+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_147 : ∀ j : Fin 25, allCheck (3675+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_148 : ∀ j : Fin 25, allCheck (3700+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_149 : ∀ j : Fin 25, allCheck (3725+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_150 : ∀ j : Fin 25, allCheck (3750+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_151 : ∀ j : Fin 25, allCheck (3775+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_152 : ∀ j : Fin 25, allCheck (3800+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_153 : ∀ j : Fin 25, allCheck (3825+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_154 : ∀ j : Fin 25, allCheck (3850+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_155 : ∀ j : Fin 25, allCheck (3875+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_156 : ∀ j : Fin 25, allCheck (3900+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_157 : ∀ j : Fin 25, allCheck (3925+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_158 : ∀ j : Fin 25, allCheck (3950+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_159 : ∀ j : Fin 25, allCheck (3975+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_160 : ∀ j : Fin 25, allCheck (4000+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_161 : ∀ j : Fin 25, allCheck (4025+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_162 : ∀ j : Fin 25, allCheck (4050+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_163 : ∀ j : Fin 25, allCheck (4075+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_164 : ∀ j : Fin 25, allCheck (4100+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_165 : ∀ j : Fin 25, allCheck (4125+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_166 : ∀ j : Fin 25, allCheck (4150+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_167 : ∀ j : Fin 25, allCheck (4175+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_168 : ∀ j : Fin 25, allCheck (4200+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_169 : ∀ j : Fin 25, allCheck (4225+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_170 : ∀ j : Fin 25, allCheck (4250+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_171 : ∀ j : Fin 25, allCheck (4275+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_172 : ∀ j : Fin 25, allCheck (4300+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_173 : ∀ j : Fin 25, allCheck (4325+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_174 : ∀ j : Fin 25, allCheck (4350+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_175 : ∀ j : Fin 25, allCheck (4375+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_176 : ∀ j : Fin 25, allCheck (4400+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_177 : ∀ j : Fin 25, allCheck (4425+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_178 : ∀ j : Fin 25, allCheck (4450+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_179 : ∀ j : Fin 25, allCheck (4475+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_180 : ∀ j : Fin 25, allCheck (4500+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_181 : ∀ j : Fin 25, allCheck (4525+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_182 : ∀ j : Fin 25, allCheck (4550+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_183 : ∀ j : Fin 25, allCheck (4575+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_184 : ∀ j : Fin 25, allCheck (4600+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_185 : ∀ j : Fin 25, allCheck (4625+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_186 : ∀ j : Fin 25, allCheck (4650+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_187 : ∀ j : Fin 25, allCheck (4675+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_188 : ∀ j : Fin 25, allCheck (4700+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_189 : ∀ j : Fin 25, allCheck (4725+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_190 : ∀ j : Fin 25, allCheck (4750+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_191 : ∀ j : Fin 25, allCheck (4775+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_192 : ∀ j : Fin 25, allCheck (4800+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_193 : ∀ j : Fin 25, allCheck (4825+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_194 : ∀ j : Fin 25, allCheck (4850+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_195 : ∀ j : Fin 25, allCheck (4875+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_196 : ∀ j : Fin 25, allCheck (4900+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_197 : ∀ j : Fin 25, allCheck (4925+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_198 : ∀ j : Fin 25, allCheck (4950+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_199 : ∀ j : Fin 25, allCheck (4975+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_200 : ∀ j : Fin 25, allCheck (5000+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_201 : ∀ j : Fin 25, allCheck (5025+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_202 : ∀ j : Fin 25, allCheck (5050+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_203 : ∀ j : Fin 25, allCheck (5075+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_204 : ∀ j : Fin 25, allCheck (5100+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_205 : ∀ j : Fin 25, allCheck (5125+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_206 : ∀ j : Fin 25, allCheck (5150+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_207 : ∀ j : Fin 25, allCheck (5175+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_208 : ∀ j : Fin 25, allCheck (5200+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_209 : ∀ j : Fin 25, allCheck (5225+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_210 : ∀ j : Fin 25, allCheck (5250+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_211 : ∀ j : Fin 25, allCheck (5275+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_212 : ∀ j : Fin 25, allCheck (5300+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_213 : ∀ j : Fin 25, allCheck (5325+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_214 : ∀ j : Fin 25, allCheck (5350+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_215 : ∀ j : Fin 25, allCheck (5375+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_216 : ∀ j : Fin 25, allCheck (5400+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_217 : ∀ j : Fin 25, allCheck (5425+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_218 : ∀ j : Fin 25, allCheck (5450+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_219 : ∀ j : Fin 25, allCheck (5475+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_220 : ∀ j : Fin 25, allCheck (5500+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_221 : ∀ j : Fin 25, allCheck (5525+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_222 : ∀ j : Fin 25, allCheck (5550+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_223 : ∀ j : Fin 25, allCheck (5575+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_224 : ∀ j : Fin 25, allCheck (5600+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_225 : ∀ j : Fin 25, allCheck (5625+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_226 : ∀ j : Fin 25, allCheck (5650+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_227 : ∀ j : Fin 25, allCheck (5675+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_228 : ∀ j : Fin 25, allCheck (5700+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_229 : ∀ j : Fin 25, allCheck (5725+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_230 : ∀ j : Fin 25, allCheck (5750+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_231 : ∀ j : Fin 25, allCheck (5775+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_232 : ∀ j : Fin 25, allCheck (5800+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_233 : ∀ j : Fin 25, allCheck (5825+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_234 : ∀ j : Fin 25, allCheck (5850+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_235 : ∀ j : Fin 25, allCheck (5875+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_236 : ∀ j : Fin 25, allCheck (5900+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_237 : ∀ j : Fin 25, allCheck (5925+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_238 : ∀ j : Fin 25, allCheck (5950+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_239 : ∀ j : Fin 25, allCheck (5975+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_240 : ∀ j : Fin 25, allCheck (6000+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_241 : ∀ j : Fin 25, allCheck (6025+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_242 : ∀ j : Fin 25, allCheck (6050+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_243 : ∀ j : Fin 25, allCheck (6075+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_244 : ∀ j : Fin 25, allCheck (6100+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_245 : ∀ j : Fin 25, allCheck (6125+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_246 : ∀ j : Fin 25, allCheck (6150+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_247 : ∀ j : Fin 25, allCheck (6175+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_248 : ∀ j : Fin 25, allCheck (6200+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_249 : ∀ j : Fin 25, allCheck (6225+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_250 : ∀ j : Fin 25, allCheck (6250+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_251 : ∀ j : Fin 25, allCheck (6275+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_252 : ∀ j : Fin 25, allCheck (6300+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_253 : ∀ j : Fin 25, allCheck (6325+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_254 : ∀ j : Fin 25, allCheck (6350+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_255 : ∀ j : Fin 25, allCheck (6375+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_256 : ∀ j : Fin 25, allCheck (6400+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_257 : ∀ j : Fin 25, allCheck (6425+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_258 : ∀ j : Fin 25, allCheck (6450+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_259 : ∀ j : Fin 25, allCheck (6475+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_260 : ∀ j : Fin 25, allCheck (6500+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_261 : ∀ j : Fin 25, allCheck (6525+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_262 : ∀ j : Fin 25, allCheck (6550+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_263 : ∀ j : Fin 25, allCheck (6575+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_264 : ∀ j : Fin 25, allCheck (6600+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_265 : ∀ j : Fin 25, allCheck (6625+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_266 : ∀ j : Fin 25, allCheck (6650+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_267 : ∀ j : Fin 25, allCheck (6675+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_268 : ∀ j : Fin 25, allCheck (6700+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_269 : ∀ j : Fin 25, allCheck (6725+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_270 : ∀ j : Fin 25, allCheck (6750+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_271 : ∀ j : Fin 25, allCheck (6775+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_272 : ∀ j : Fin 25, allCheck (6800+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_273 : ∀ j : Fin 25, allCheck (6825+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_274 : ∀ j : Fin 25, allCheck (6850+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_275 : ∀ j : Fin 25, allCheck (6875+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_276 : ∀ j : Fin 25, allCheck (6900+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_277 : ∀ j : Fin 25, allCheck (6925+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_278 : ∀ j : Fin 25, allCheck (6950+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_279 : ∀ j : Fin 25, allCheck (6975+j.val) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cert_block_280 : ∀ j : Fin 25, allCheck (7000+j.val) := by
  decide +kernel
end A077223

namespace A077223

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma all_checked (i : ℕ) (hi : i ≤ 7000) : allCheck i := by
  have h : ∀ b ≤ 280, ∀ j:Fin 25, allCheck (25*b+j.val) := by
    intro b hb j
    by_cases h140 : b ≤ 140
    ·
      by_cases h70 : b ≤ 70
      ·
        by_cases h35 : b ≤ 35
        ·
          by_cases h17 : b ≤ 17
          ·
            by_cases h8 : b ≤ 8
            ·
              by_cases h4 : b ≤ 4
              ·
                by_cases h2 : b ≤ 2
                ·
                  by_cases h1 : b ≤ 1
                  ·
                    by_cases h0 : b ≤ 0
                    ·
                      have he : b = 0 := by omega
                      subst b
                      exact cert_block_0 j
                    ·
                      have he : b = 1 := by omega
                      subst b
                      exact cert_block_1 j
                  ·
                    have he : b = 2 := by omega
                    subst b
                    exact cert_block_2 j
                ·
                  by_cases h3 : b ≤ 3
                  ·
                    have he : b = 3 := by omega
                    subst b
                    exact cert_block_3 j
                  ·
                    have he : b = 4 := by omega
                    subst b
                    exact cert_block_4 j
              ·
                by_cases h6 : b ≤ 6
                ·
                  by_cases h5 : b ≤ 5
                  ·
                    have he : b = 5 := by omega
                    subst b
                    exact cert_block_5 j
                  ·
                    have he : b = 6 := by omega
                    subst b
                    exact cert_block_6 j
                ·
                  by_cases h7 : b ≤ 7
                  ·
                    have he : b = 7 := by omega
                    subst b
                    exact cert_block_7 j
                  ·
                    have he : b = 8 := by omega
                    subst b
                    exact cert_block_8 j
            ·
              by_cases h13 : b ≤ 13
              ·
                by_cases h11 : b ≤ 11
                ·
                  by_cases h10 : b ≤ 10
                  ·
                    by_cases h9 : b ≤ 9
                    ·
                      have he : b = 9 := by omega
                      subst b
                      exact cert_block_9 j
                    ·
                      have he : b = 10 := by omega
                      subst b
                      exact cert_block_10 j
                  ·
                    have he : b = 11 := by omega
                    subst b
                    exact cert_block_11 j
                ·
                  by_cases h12 : b ≤ 12
                  ·
                    have he : b = 12 := by omega
                    subst b
                    exact cert_block_12 j
                  ·
                    have he : b = 13 := by omega
                    subst b
                    exact cert_block_13 j
              ·
                by_cases h15 : b ≤ 15
                ·
                  by_cases h14 : b ≤ 14
                  ·
                    have he : b = 14 := by omega
                    subst b
                    exact cert_block_14 j
                  ·
                    have he : b = 15 := by omega
                    subst b
                    exact cert_block_15 j
                ·
                  by_cases h16 : b ≤ 16
                  ·
                    have he : b = 16 := by omega
                    subst b
                    exact cert_block_16 j
                  ·
                    have he : b = 17 := by omega
                    subst b
                    exact cert_block_17 j
          ·
            by_cases h26 : b ≤ 26
            ·
              by_cases h22 : b ≤ 22
              ·
                by_cases h20 : b ≤ 20
                ·
                  by_cases h19 : b ≤ 19
                  ·
                    by_cases h18 : b ≤ 18
                    ·
                      have he : b = 18 := by omega
                      subst b
                      exact cert_block_18 j
                    ·
                      have he : b = 19 := by omega
                      subst b
                      exact cert_block_19 j
                  ·
                    have he : b = 20 := by omega
                    subst b
                    exact cert_block_20 j
                ·
                  by_cases h21 : b ≤ 21
                  ·
                    have he : b = 21 := by omega
                    subst b
                    exact cert_block_21 j
                  ·
                    have he : b = 22 := by omega
                    subst b
                    exact cert_block_22 j
              ·
                by_cases h24 : b ≤ 24
                ·
                  by_cases h23 : b ≤ 23
                  ·
                    have he : b = 23 := by omega
                    subst b
                    exact cert_block_23 j
                  ·
                    have he : b = 24 := by omega
                    subst b
                    exact cert_block_24 j
                ·
                  by_cases h25 : b ≤ 25
                  ·
                    have he : b = 25 := by omega
                    subst b
                    exact cert_block_25 j
                  ·
                    have he : b = 26 := by omega
                    subst b
                    exact cert_block_26 j
            ·
              by_cases h31 : b ≤ 31
              ·
                by_cases h29 : b ≤ 29
                ·
                  by_cases h28 : b ≤ 28
                  ·
                    by_cases h27 : b ≤ 27
                    ·
                      have he : b = 27 := by omega
                      subst b
                      exact cert_block_27 j
                    ·
                      have he : b = 28 := by omega
                      subst b
                      exact cert_block_28 j
                  ·
                    have he : b = 29 := by omega
                    subst b
                    exact cert_block_29 j
                ·
                  by_cases h30 : b ≤ 30
                  ·
                    have he : b = 30 := by omega
                    subst b
                    exact cert_block_30 j
                  ·
                    have he : b = 31 := by omega
                    subst b
                    exact cert_block_31 j
              ·
                by_cases h33 : b ≤ 33
                ·
                  by_cases h32 : b ≤ 32
                  ·
                    have he : b = 32 := by omega
                    subst b
                    exact cert_block_32 j
                  ·
                    have he : b = 33 := by omega
                    subst b
                    exact cert_block_33 j
                ·
                  by_cases h34 : b ≤ 34
                  ·
                    have he : b = 34 := by omega
                    subst b
                    exact cert_block_34 j
                  ·
                    have he : b = 35 := by omega
                    subst b
                    exact cert_block_35 j
        ·
          by_cases h53 : b ≤ 53
          ·
            by_cases h44 : b ≤ 44
            ·
              by_cases h40 : b ≤ 40
              ·
                by_cases h38 : b ≤ 38
                ·
                  by_cases h37 : b ≤ 37
                  ·
                    by_cases h36 : b ≤ 36
                    ·
                      have he : b = 36 := by omega
                      subst b
                      exact cert_block_36 j
                    ·
                      have he : b = 37 := by omega
                      subst b
                      exact cert_block_37 j
                  ·
                    have he : b = 38 := by omega
                    subst b
                    exact cert_block_38 j
                ·
                  by_cases h39 : b ≤ 39
                  ·
                    have he : b = 39 := by omega
                    subst b
                    exact cert_block_39 j
                  ·
                    have he : b = 40 := by omega
                    subst b
                    exact cert_block_40 j
              ·
                by_cases h42 : b ≤ 42
                ·
                  by_cases h41 : b ≤ 41
                  ·
                    have he : b = 41 := by omega
                    subst b
                    exact cert_block_41 j
                  ·
                    have he : b = 42 := by omega
                    subst b
                    exact cert_block_42 j
                ·
                  by_cases h43 : b ≤ 43
                  ·
                    have he : b = 43 := by omega
                    subst b
                    exact cert_block_43 j
                  ·
                    have he : b = 44 := by omega
                    subst b
                    exact cert_block_44 j
            ·
              by_cases h49 : b ≤ 49
              ·
                by_cases h47 : b ≤ 47
                ·
                  by_cases h46 : b ≤ 46
                  ·
                    by_cases h45 : b ≤ 45
                    ·
                      have he : b = 45 := by omega
                      subst b
                      exact cert_block_45 j
                    ·
                      have he : b = 46 := by omega
                      subst b
                      exact cert_block_46 j
                  ·
                    have he : b = 47 := by omega
                    subst b
                    exact cert_block_47 j
                ·
                  by_cases h48 : b ≤ 48
                  ·
                    have he : b = 48 := by omega
                    subst b
                    exact cert_block_48 j
                  ·
                    have he : b = 49 := by omega
                    subst b
                    exact cert_block_49 j
              ·
                by_cases h51 : b ≤ 51
                ·
                  by_cases h50 : b ≤ 50
                  ·
                    have he : b = 50 := by omega
                    subst b
                    exact cert_block_50 j
                  ·
                    have he : b = 51 := by omega
                    subst b
                    exact cert_block_51 j
                ·
                  by_cases h52 : b ≤ 52
                  ·
                    have he : b = 52 := by omega
                    subst b
                    exact cert_block_52 j
                  ·
                    have he : b = 53 := by omega
                    subst b
                    exact cert_block_53 j
          ·
            by_cases h62 : b ≤ 62
            ·
              by_cases h58 : b ≤ 58
              ·
                by_cases h56 : b ≤ 56
                ·
                  by_cases h55 : b ≤ 55
                  ·
                    by_cases h54 : b ≤ 54
                    ·
                      have he : b = 54 := by omega
                      subst b
                      exact cert_block_54 j
                    ·
                      have he : b = 55 := by omega
                      subst b
                      exact cert_block_55 j
                  ·
                    have he : b = 56 := by omega
                    subst b
                    exact cert_block_56 j
                ·
                  by_cases h57 : b ≤ 57
                  ·
                    have he : b = 57 := by omega
                    subst b
                    exact cert_block_57 j
                  ·
                    have he : b = 58 := by omega
                    subst b
                    exact cert_block_58 j
              ·
                by_cases h60 : b ≤ 60
                ·
                  by_cases h59 : b ≤ 59
                  ·
                    have he : b = 59 := by omega
                    subst b
                    exact cert_block_59 j
                  ·
                    have he : b = 60 := by omega
                    subst b
                    exact cert_block_60 j
                ·
                  by_cases h61 : b ≤ 61
                  ·
                    have he : b = 61 := by omega
                    subst b
                    exact cert_block_61 j
                  ·
                    have he : b = 62 := by omega
                    subst b
                    exact cert_block_62 j
            ·
              by_cases h66 : b ≤ 66
              ·
                by_cases h64 : b ≤ 64
                ·
                  by_cases h63 : b ≤ 63
                  ·
                    have he : b = 63 := by omega
                    subst b
                    exact cert_block_63 j
                  ·
                    have he : b = 64 := by omega
                    subst b
                    exact cert_block_64 j
                ·
                  by_cases h65 : b ≤ 65
                  ·
                    have he : b = 65 := by omega
                    subst b
                    exact cert_block_65 j
                  ·
                    have he : b = 66 := by omega
                    subst b
                    exact cert_block_66 j
              ·
                by_cases h68 : b ≤ 68
                ·
                  by_cases h67 : b ≤ 67
                  ·
                    have he : b = 67 := by omega
                    subst b
                    exact cert_block_67 j
                  ·
                    have he : b = 68 := by omega
                    subst b
                    exact cert_block_68 j
                ·
                  by_cases h69 : b ≤ 69
                  ·
                    have he : b = 69 := by omega
                    subst b
                    exact cert_block_69 j
                  ·
                    have he : b = 70 := by omega
                    subst b
                    exact cert_block_70 j
      ·
        by_cases h105 : b ≤ 105
        ·
          by_cases h88 : b ≤ 88
          ·
            by_cases h79 : b ≤ 79
            ·
              by_cases h75 : b ≤ 75
              ·
                by_cases h73 : b ≤ 73
                ·
                  by_cases h72 : b ≤ 72
                  ·
                    by_cases h71 : b ≤ 71
                    ·
                      have he : b = 71 := by omega
                      subst b
                      exact cert_block_71 j
                    ·
                      have he : b = 72 := by omega
                      subst b
                      exact cert_block_72 j
                  ·
                    have he : b = 73 := by omega
                    subst b
                    exact cert_block_73 j
                ·
                  by_cases h74 : b ≤ 74
                  ·
                    have he : b = 74 := by omega
                    subst b
                    exact cert_block_74 j
                  ·
                    have he : b = 75 := by omega
                    subst b
                    exact cert_block_75 j
              ·
                by_cases h77 : b ≤ 77
                ·
                  by_cases h76 : b ≤ 76
                  ·
                    have he : b = 76 := by omega
                    subst b
                    exact cert_block_76 j
                  ·
                    have he : b = 77 := by omega
                    subst b
                    exact cert_block_77 j
                ·
                  by_cases h78 : b ≤ 78
                  ·
                    have he : b = 78 := by omega
                    subst b
                    exact cert_block_78 j
                  ·
                    have he : b = 79 := by omega
                    subst b
                    exact cert_block_79 j
            ·
              by_cases h84 : b ≤ 84
              ·
                by_cases h82 : b ≤ 82
                ·
                  by_cases h81 : b ≤ 81
                  ·
                    by_cases h80 : b ≤ 80
                    ·
                      have he : b = 80 := by omega
                      subst b
                      exact cert_block_80 j
                    ·
                      have he : b = 81 := by omega
                      subst b
                      exact cert_block_81 j
                  ·
                    have he : b = 82 := by omega
                    subst b
                    exact cert_block_82 j
                ·
                  by_cases h83 : b ≤ 83
                  ·
                    have he : b = 83 := by omega
                    subst b
                    exact cert_block_83 j
                  ·
                    have he : b = 84 := by omega
                    subst b
                    exact cert_block_84 j
              ·
                by_cases h86 : b ≤ 86
                ·
                  by_cases h85 : b ≤ 85
                  ·
                    have he : b = 85 := by omega
                    subst b
                    exact cert_block_85 j
                  ·
                    have he : b = 86 := by omega
                    subst b
                    exact cert_block_86 j
                ·
                  by_cases h87 : b ≤ 87
                  ·
                    have he : b = 87 := by omega
                    subst b
                    exact cert_block_87 j
                  ·
                    have he : b = 88 := by omega
                    subst b
                    exact cert_block_88 j
          ·
            by_cases h97 : b ≤ 97
            ·
              by_cases h93 : b ≤ 93
              ·
                by_cases h91 : b ≤ 91
                ·
                  by_cases h90 : b ≤ 90
                  ·
                    by_cases h89 : b ≤ 89
                    ·
                      have he : b = 89 := by omega
                      subst b
                      exact cert_block_89 j
                    ·
                      have he : b = 90 := by omega
                      subst b
                      exact cert_block_90 j
                  ·
                    have he : b = 91 := by omega
                    subst b
                    exact cert_block_91 j
                ·
                  by_cases h92 : b ≤ 92
                  ·
                    have he : b = 92 := by omega
                    subst b
                    exact cert_block_92 j
                  ·
                    have he : b = 93 := by omega
                    subst b
                    exact cert_block_93 j
              ·
                by_cases h95 : b ≤ 95
                ·
                  by_cases h94 : b ≤ 94
                  ·
                    have he : b = 94 := by omega
                    subst b
                    exact cert_block_94 j
                  ·
                    have he : b = 95 := by omega
                    subst b
                    exact cert_block_95 j
                ·
                  by_cases h96 : b ≤ 96
                  ·
                    have he : b = 96 := by omega
                    subst b
                    exact cert_block_96 j
                  ·
                    have he : b = 97 := by omega
                    subst b
                    exact cert_block_97 j
            ·
              by_cases h101 : b ≤ 101
              ·
                by_cases h99 : b ≤ 99
                ·
                  by_cases h98 : b ≤ 98
                  ·
                    have he : b = 98 := by omega
                    subst b
                    exact cert_block_98 j
                  ·
                    have he : b = 99 := by omega
                    subst b
                    exact cert_block_99 j
                ·
                  by_cases h100 : b ≤ 100
                  ·
                    have he : b = 100 := by omega
                    subst b
                    exact cert_block_100 j
                  ·
                    have he : b = 101 := by omega
                    subst b
                    exact cert_block_101 j
              ·
                by_cases h103 : b ≤ 103
                ·
                  by_cases h102 : b ≤ 102
                  ·
                    have he : b = 102 := by omega
                    subst b
                    exact cert_block_102 j
                  ·
                    have he : b = 103 := by omega
                    subst b
                    exact cert_block_103 j
                ·
                  by_cases h104 : b ≤ 104
                  ·
                    have he : b = 104 := by omega
                    subst b
                    exact cert_block_104 j
                  ·
                    have he : b = 105 := by omega
                    subst b
                    exact cert_block_105 j
        ·
          by_cases h123 : b ≤ 123
          ·
            by_cases h114 : b ≤ 114
            ·
              by_cases h110 : b ≤ 110
              ·
                by_cases h108 : b ≤ 108
                ·
                  by_cases h107 : b ≤ 107
                  ·
                    by_cases h106 : b ≤ 106
                    ·
                      have he : b = 106 := by omega
                      subst b
                      exact cert_block_106 j
                    ·
                      have he : b = 107 := by omega
                      subst b
                      exact cert_block_107 j
                  ·
                    have he : b = 108 := by omega
                    subst b
                    exact cert_block_108 j
                ·
                  by_cases h109 : b ≤ 109
                  ·
                    have he : b = 109 := by omega
                    subst b
                    exact cert_block_109 j
                  ·
                    have he : b = 110 := by omega
                    subst b
                    exact cert_block_110 j
              ·
                by_cases h112 : b ≤ 112
                ·
                  by_cases h111 : b ≤ 111
                  ·
                    have he : b = 111 := by omega
                    subst b
                    exact cert_block_111 j
                  ·
                    have he : b = 112 := by omega
                    subst b
                    exact cert_block_112 j
                ·
                  by_cases h113 : b ≤ 113
                  ·
                    have he : b = 113 := by omega
                    subst b
                    exact cert_block_113 j
                  ·
                    have he : b = 114 := by omega
                    subst b
                    exact cert_block_114 j
            ·
              by_cases h119 : b ≤ 119
              ·
                by_cases h117 : b ≤ 117
                ·
                  by_cases h116 : b ≤ 116
                  ·
                    by_cases h115 : b ≤ 115
                    ·
                      have he : b = 115 := by omega
                      subst b
                      exact cert_block_115 j
                    ·
                      have he : b = 116 := by omega
                      subst b
                      exact cert_block_116 j
                  ·
                    have he : b = 117 := by omega
                    subst b
                    exact cert_block_117 j
                ·
                  by_cases h118 : b ≤ 118
                  ·
                    have he : b = 118 := by omega
                    subst b
                    exact cert_block_118 j
                  ·
                    have he : b = 119 := by omega
                    subst b
                    exact cert_block_119 j
              ·
                by_cases h121 : b ≤ 121
                ·
                  by_cases h120 : b ≤ 120
                  ·
                    have he : b = 120 := by omega
                    subst b
                    exact cert_block_120 j
                  ·
                    have he : b = 121 := by omega
                    subst b
                    exact cert_block_121 j
                ·
                  by_cases h122 : b ≤ 122
                  ·
                    have he : b = 122 := by omega
                    subst b
                    exact cert_block_122 j
                  ·
                    have he : b = 123 := by omega
                    subst b
                    exact cert_block_123 j
          ·
            by_cases h132 : b ≤ 132
            ·
              by_cases h128 : b ≤ 128
              ·
                by_cases h126 : b ≤ 126
                ·
                  by_cases h125 : b ≤ 125
                  ·
                    by_cases h124 : b ≤ 124
                    ·
                      have he : b = 124 := by omega
                      subst b
                      exact cert_block_124 j
                    ·
                      have he : b = 125 := by omega
                      subst b
                      exact cert_block_125 j
                  ·
                    have he : b = 126 := by omega
                    subst b
                    exact cert_block_126 j
                ·
                  by_cases h127 : b ≤ 127
                  ·
                    have he : b = 127 := by omega
                    subst b
                    exact cert_block_127 j
                  ·
                    have he : b = 128 := by omega
                    subst b
                    exact cert_block_128 j
              ·
                by_cases h130 : b ≤ 130
                ·
                  by_cases h129 : b ≤ 129
                  ·
                    have he : b = 129 := by omega
                    subst b
                    exact cert_block_129 j
                  ·
                    have he : b = 130 := by omega
                    subst b
                    exact cert_block_130 j
                ·
                  by_cases h131 : b ≤ 131
                  ·
                    have he : b = 131 := by omega
                    subst b
                    exact cert_block_131 j
                  ·
                    have he : b = 132 := by omega
                    subst b
                    exact cert_block_132 j
            ·
              by_cases h136 : b ≤ 136
              ·
                by_cases h134 : b ≤ 134
                ·
                  by_cases h133 : b ≤ 133
                  ·
                    have he : b = 133 := by omega
                    subst b
                    exact cert_block_133 j
                  ·
                    have he : b = 134 := by omega
                    subst b
                    exact cert_block_134 j
                ·
                  by_cases h135 : b ≤ 135
                  ·
                    have he : b = 135 := by omega
                    subst b
                    exact cert_block_135 j
                  ·
                    have he : b = 136 := by omega
                    subst b
                    exact cert_block_136 j
              ·
                by_cases h138 : b ≤ 138
                ·
                  by_cases h137 : b ≤ 137
                  ·
                    have he : b = 137 := by omega
                    subst b
                    exact cert_block_137 j
                  ·
                    have he : b = 138 := by omega
                    subst b
                    exact cert_block_138 j
                ·
                  by_cases h139 : b ≤ 139
                  ·
                    have he : b = 139 := by omega
                    subst b
                    exact cert_block_139 j
                  ·
                    have he : b = 140 := by omega
                    subst b
                    exact cert_block_140 j
    ·
      by_cases h210 : b ≤ 210
      ·
        by_cases h175 : b ≤ 175
        ·
          by_cases h158 : b ≤ 158
          ·
            by_cases h149 : b ≤ 149
            ·
              by_cases h145 : b ≤ 145
              ·
                by_cases h143 : b ≤ 143
                ·
                  by_cases h142 : b ≤ 142
                  ·
                    by_cases h141 : b ≤ 141
                    ·
                      have he : b = 141 := by omega
                      subst b
                      exact cert_block_141 j
                    ·
                      have he : b = 142 := by omega
                      subst b
                      exact cert_block_142 j
                  ·
                    have he : b = 143 := by omega
                    subst b
                    exact cert_block_143 j
                ·
                  by_cases h144 : b ≤ 144
                  ·
                    have he : b = 144 := by omega
                    subst b
                    exact cert_block_144 j
                  ·
                    have he : b = 145 := by omega
                    subst b
                    exact cert_block_145 j
              ·
                by_cases h147 : b ≤ 147
                ·
                  by_cases h146 : b ≤ 146
                  ·
                    have he : b = 146 := by omega
                    subst b
                    exact cert_block_146 j
                  ·
                    have he : b = 147 := by omega
                    subst b
                    exact cert_block_147 j
                ·
                  by_cases h148 : b ≤ 148
                  ·
                    have he : b = 148 := by omega
                    subst b
                    exact cert_block_148 j
                  ·
                    have he : b = 149 := by omega
                    subst b
                    exact cert_block_149 j
            ·
              by_cases h154 : b ≤ 154
              ·
                by_cases h152 : b ≤ 152
                ·
                  by_cases h151 : b ≤ 151
                  ·
                    by_cases h150 : b ≤ 150
                    ·
                      have he : b = 150 := by omega
                      subst b
                      exact cert_block_150 j
                    ·
                      have he : b = 151 := by omega
                      subst b
                      exact cert_block_151 j
                  ·
                    have he : b = 152 := by omega
                    subst b
                    exact cert_block_152 j
                ·
                  by_cases h153 : b ≤ 153
                  ·
                    have he : b = 153 := by omega
                    subst b
                    exact cert_block_153 j
                  ·
                    have he : b = 154 := by omega
                    subst b
                    exact cert_block_154 j
              ·
                by_cases h156 : b ≤ 156
                ·
                  by_cases h155 : b ≤ 155
                  ·
                    have he : b = 155 := by omega
                    subst b
                    exact cert_block_155 j
                  ·
                    have he : b = 156 := by omega
                    subst b
                    exact cert_block_156 j
                ·
                  by_cases h157 : b ≤ 157
                  ·
                    have he : b = 157 := by omega
                    subst b
                    exact cert_block_157 j
                  ·
                    have he : b = 158 := by omega
                    subst b
                    exact cert_block_158 j
          ·
            by_cases h167 : b ≤ 167
            ·
              by_cases h163 : b ≤ 163
              ·
                by_cases h161 : b ≤ 161
                ·
                  by_cases h160 : b ≤ 160
                  ·
                    by_cases h159 : b ≤ 159
                    ·
                      have he : b = 159 := by omega
                      subst b
                      exact cert_block_159 j
                    ·
                      have he : b = 160 := by omega
                      subst b
                      exact cert_block_160 j
                  ·
                    have he : b = 161 := by omega
                    subst b
                    exact cert_block_161 j
                ·
                  by_cases h162 : b ≤ 162
                  ·
                    have he : b = 162 := by omega
                    subst b
                    exact cert_block_162 j
                  ·
                    have he : b = 163 := by omega
                    subst b
                    exact cert_block_163 j
              ·
                by_cases h165 : b ≤ 165
                ·
                  by_cases h164 : b ≤ 164
                  ·
                    have he : b = 164 := by omega
                    subst b
                    exact cert_block_164 j
                  ·
                    have he : b = 165 := by omega
                    subst b
                    exact cert_block_165 j
                ·
                  by_cases h166 : b ≤ 166
                  ·
                    have he : b = 166 := by omega
                    subst b
                    exact cert_block_166 j
                  ·
                    have he : b = 167 := by omega
                    subst b
                    exact cert_block_167 j
            ·
              by_cases h171 : b ≤ 171
              ·
                by_cases h169 : b ≤ 169
                ·
                  by_cases h168 : b ≤ 168
                  ·
                    have he : b = 168 := by omega
                    subst b
                    exact cert_block_168 j
                  ·
                    have he : b = 169 := by omega
                    subst b
                    exact cert_block_169 j
                ·
                  by_cases h170 : b ≤ 170
                  ·
                    have he : b = 170 := by omega
                    subst b
                    exact cert_block_170 j
                  ·
                    have he : b = 171 := by omega
                    subst b
                    exact cert_block_171 j
              ·
                by_cases h173 : b ≤ 173
                ·
                  by_cases h172 : b ≤ 172
                  ·
                    have he : b = 172 := by omega
                    subst b
                    exact cert_block_172 j
                  ·
                    have he : b = 173 := by omega
                    subst b
                    exact cert_block_173 j
                ·
                  by_cases h174 : b ≤ 174
                  ·
                    have he : b = 174 := by omega
                    subst b
                    exact cert_block_174 j
                  ·
                    have he : b = 175 := by omega
                    subst b
                    exact cert_block_175 j
        ·
          by_cases h193 : b ≤ 193
          ·
            by_cases h184 : b ≤ 184
            ·
              by_cases h180 : b ≤ 180
              ·
                by_cases h178 : b ≤ 178
                ·
                  by_cases h177 : b ≤ 177
                  ·
                    by_cases h176 : b ≤ 176
                    ·
                      have he : b = 176 := by omega
                      subst b
                      exact cert_block_176 j
                    ·
                      have he : b = 177 := by omega
                      subst b
                      exact cert_block_177 j
                  ·
                    have he : b = 178 := by omega
                    subst b
                    exact cert_block_178 j
                ·
                  by_cases h179 : b ≤ 179
                  ·
                    have he : b = 179 := by omega
                    subst b
                    exact cert_block_179 j
                  ·
                    have he : b = 180 := by omega
                    subst b
                    exact cert_block_180 j
              ·
                by_cases h182 : b ≤ 182
                ·
                  by_cases h181 : b ≤ 181
                  ·
                    have he : b = 181 := by omega
                    subst b
                    exact cert_block_181 j
                  ·
                    have he : b = 182 := by omega
                    subst b
                    exact cert_block_182 j
                ·
                  by_cases h183 : b ≤ 183
                  ·
                    have he : b = 183 := by omega
                    subst b
                    exact cert_block_183 j
                  ·
                    have he : b = 184 := by omega
                    subst b
                    exact cert_block_184 j
            ·
              by_cases h189 : b ≤ 189
              ·
                by_cases h187 : b ≤ 187
                ·
                  by_cases h186 : b ≤ 186
                  ·
                    by_cases h185 : b ≤ 185
                    ·
                      have he : b = 185 := by omega
                      subst b
                      exact cert_block_185 j
                    ·
                      have he : b = 186 := by omega
                      subst b
                      exact cert_block_186 j
                  ·
                    have he : b = 187 := by omega
                    subst b
                    exact cert_block_187 j
                ·
                  by_cases h188 : b ≤ 188
                  ·
                    have he : b = 188 := by omega
                    subst b
                    exact cert_block_188 j
                  ·
                    have he : b = 189 := by omega
                    subst b
                    exact cert_block_189 j
              ·
                by_cases h191 : b ≤ 191
                ·
                  by_cases h190 : b ≤ 190
                  ·
                    have he : b = 190 := by omega
                    subst b
                    exact cert_block_190 j
                  ·
                    have he : b = 191 := by omega
                    subst b
                    exact cert_block_191 j
                ·
                  by_cases h192 : b ≤ 192
                  ·
                    have he : b = 192 := by omega
                    subst b
                    exact cert_block_192 j
                  ·
                    have he : b = 193 := by omega
                    subst b
                    exact cert_block_193 j
          ·
            by_cases h202 : b ≤ 202
            ·
              by_cases h198 : b ≤ 198
              ·
                by_cases h196 : b ≤ 196
                ·
                  by_cases h195 : b ≤ 195
                  ·
                    by_cases h194 : b ≤ 194
                    ·
                      have he : b = 194 := by omega
                      subst b
                      exact cert_block_194 j
                    ·
                      have he : b = 195 := by omega
                      subst b
                      exact cert_block_195 j
                  ·
                    have he : b = 196 := by omega
                    subst b
                    exact cert_block_196 j
                ·
                  by_cases h197 : b ≤ 197
                  ·
                    have he : b = 197 := by omega
                    subst b
                    exact cert_block_197 j
                  ·
                    have he : b = 198 := by omega
                    subst b
                    exact cert_block_198 j
              ·
                by_cases h200 : b ≤ 200
                ·
                  by_cases h199 : b ≤ 199
                  ·
                    have he : b = 199 := by omega
                    subst b
                    exact cert_block_199 j
                  ·
                    have he : b = 200 := by omega
                    subst b
                    exact cert_block_200 j
                ·
                  by_cases h201 : b ≤ 201
                  ·
                    have he : b = 201 := by omega
                    subst b
                    exact cert_block_201 j
                  ·
                    have he : b = 202 := by omega
                    subst b
                    exact cert_block_202 j
            ·
              by_cases h206 : b ≤ 206
              ·
                by_cases h204 : b ≤ 204
                ·
                  by_cases h203 : b ≤ 203
                  ·
                    have he : b = 203 := by omega
                    subst b
                    exact cert_block_203 j
                  ·
                    have he : b = 204 := by omega
                    subst b
                    exact cert_block_204 j
                ·
                  by_cases h205 : b ≤ 205
                  ·
                    have he : b = 205 := by omega
                    subst b
                    exact cert_block_205 j
                  ·
                    have he : b = 206 := by omega
                    subst b
                    exact cert_block_206 j
              ·
                by_cases h208 : b ≤ 208
                ·
                  by_cases h207 : b ≤ 207
                  ·
                    have he : b = 207 := by omega
                    subst b
                    exact cert_block_207 j
                  ·
                    have he : b = 208 := by omega
                    subst b
                    exact cert_block_208 j
                ·
                  by_cases h209 : b ≤ 209
                  ·
                    have he : b = 209 := by omega
                    subst b
                    exact cert_block_209 j
                  ·
                    have he : b = 210 := by omega
                    subst b
                    exact cert_block_210 j
      ·
        by_cases h245 : b ≤ 245
        ·
          by_cases h228 : b ≤ 228
          ·
            by_cases h219 : b ≤ 219
            ·
              by_cases h215 : b ≤ 215
              ·
                by_cases h213 : b ≤ 213
                ·
                  by_cases h212 : b ≤ 212
                  ·
                    by_cases h211 : b ≤ 211
                    ·
                      have he : b = 211 := by omega
                      subst b
                      exact cert_block_211 j
                    ·
                      have he : b = 212 := by omega
                      subst b
                      exact cert_block_212 j
                  ·
                    have he : b = 213 := by omega
                    subst b
                    exact cert_block_213 j
                ·
                  by_cases h214 : b ≤ 214
                  ·
                    have he : b = 214 := by omega
                    subst b
                    exact cert_block_214 j
                  ·
                    have he : b = 215 := by omega
                    subst b
                    exact cert_block_215 j
              ·
                by_cases h217 : b ≤ 217
                ·
                  by_cases h216 : b ≤ 216
                  ·
                    have he : b = 216 := by omega
                    subst b
                    exact cert_block_216 j
                  ·
                    have he : b = 217 := by omega
                    subst b
                    exact cert_block_217 j
                ·
                  by_cases h218 : b ≤ 218
                  ·
                    have he : b = 218 := by omega
                    subst b
                    exact cert_block_218 j
                  ·
                    have he : b = 219 := by omega
                    subst b
                    exact cert_block_219 j
            ·
              by_cases h224 : b ≤ 224
              ·
                by_cases h222 : b ≤ 222
                ·
                  by_cases h221 : b ≤ 221
                  ·
                    by_cases h220 : b ≤ 220
                    ·
                      have he : b = 220 := by omega
                      subst b
                      exact cert_block_220 j
                    ·
                      have he : b = 221 := by omega
                      subst b
                      exact cert_block_221 j
                  ·
                    have he : b = 222 := by omega
                    subst b
                    exact cert_block_222 j
                ·
                  by_cases h223 : b ≤ 223
                  ·
                    have he : b = 223 := by omega
                    subst b
                    exact cert_block_223 j
                  ·
                    have he : b = 224 := by omega
                    subst b
                    exact cert_block_224 j
              ·
                by_cases h226 : b ≤ 226
                ·
                  by_cases h225 : b ≤ 225
                  ·
                    have he : b = 225 := by omega
                    subst b
                    exact cert_block_225 j
                  ·
                    have he : b = 226 := by omega
                    subst b
                    exact cert_block_226 j
                ·
                  by_cases h227 : b ≤ 227
                  ·
                    have he : b = 227 := by omega
                    subst b
                    exact cert_block_227 j
                  ·
                    have he : b = 228 := by omega
                    subst b
                    exact cert_block_228 j
          ·
            by_cases h237 : b ≤ 237
            ·
              by_cases h233 : b ≤ 233
              ·
                by_cases h231 : b ≤ 231
                ·
                  by_cases h230 : b ≤ 230
                  ·
                    by_cases h229 : b ≤ 229
                    ·
                      have he : b = 229 := by omega
                      subst b
                      exact cert_block_229 j
                    ·
                      have he : b = 230 := by omega
                      subst b
                      exact cert_block_230 j
                  ·
                    have he : b = 231 := by omega
                    subst b
                    exact cert_block_231 j
                ·
                  by_cases h232 : b ≤ 232
                  ·
                    have he : b = 232 := by omega
                    subst b
                    exact cert_block_232 j
                  ·
                    have he : b = 233 := by omega
                    subst b
                    exact cert_block_233 j
              ·
                by_cases h235 : b ≤ 235
                ·
                  by_cases h234 : b ≤ 234
                  ·
                    have he : b = 234 := by omega
                    subst b
                    exact cert_block_234 j
                  ·
                    have he : b = 235 := by omega
                    subst b
                    exact cert_block_235 j
                ·
                  by_cases h236 : b ≤ 236
                  ·
                    have he : b = 236 := by omega
                    subst b
                    exact cert_block_236 j
                  ·
                    have he : b = 237 := by omega
                    subst b
                    exact cert_block_237 j
            ·
              by_cases h241 : b ≤ 241
              ·
                by_cases h239 : b ≤ 239
                ·
                  by_cases h238 : b ≤ 238
                  ·
                    have he : b = 238 := by omega
                    subst b
                    exact cert_block_238 j
                  ·
                    have he : b = 239 := by omega
                    subst b
                    exact cert_block_239 j
                ·
                  by_cases h240 : b ≤ 240
                  ·
                    have he : b = 240 := by omega
                    subst b
                    exact cert_block_240 j
                  ·
                    have he : b = 241 := by omega
                    subst b
                    exact cert_block_241 j
              ·
                by_cases h243 : b ≤ 243
                ·
                  by_cases h242 : b ≤ 242
                  ·
                    have he : b = 242 := by omega
                    subst b
                    exact cert_block_242 j
                  ·
                    have he : b = 243 := by omega
                    subst b
                    exact cert_block_243 j
                ·
                  by_cases h244 : b ≤ 244
                  ·
                    have he : b = 244 := by omega
                    subst b
                    exact cert_block_244 j
                  ·
                    have he : b = 245 := by omega
                    subst b
                    exact cert_block_245 j
        ·
          by_cases h263 : b ≤ 263
          ·
            by_cases h254 : b ≤ 254
            ·
              by_cases h250 : b ≤ 250
              ·
                by_cases h248 : b ≤ 248
                ·
                  by_cases h247 : b ≤ 247
                  ·
                    by_cases h246 : b ≤ 246
                    ·
                      have he : b = 246 := by omega
                      subst b
                      exact cert_block_246 j
                    ·
                      have he : b = 247 := by omega
                      subst b
                      exact cert_block_247 j
                  ·
                    have he : b = 248 := by omega
                    subst b
                    exact cert_block_248 j
                ·
                  by_cases h249 : b ≤ 249
                  ·
                    have he : b = 249 := by omega
                    subst b
                    exact cert_block_249 j
                  ·
                    have he : b = 250 := by omega
                    subst b
                    exact cert_block_250 j
              ·
                by_cases h252 : b ≤ 252
                ·
                  by_cases h251 : b ≤ 251
                  ·
                    have he : b = 251 := by omega
                    subst b
                    exact cert_block_251 j
                  ·
                    have he : b = 252 := by omega
                    subst b
                    exact cert_block_252 j
                ·
                  by_cases h253 : b ≤ 253
                  ·
                    have he : b = 253 := by omega
                    subst b
                    exact cert_block_253 j
                  ·
                    have he : b = 254 := by omega
                    subst b
                    exact cert_block_254 j
            ·
              by_cases h259 : b ≤ 259
              ·
                by_cases h257 : b ≤ 257
                ·
                  by_cases h256 : b ≤ 256
                  ·
                    by_cases h255 : b ≤ 255
                    ·
                      have he : b = 255 := by omega
                      subst b
                      exact cert_block_255 j
                    ·
                      have he : b = 256 := by omega
                      subst b
                      exact cert_block_256 j
                  ·
                    have he : b = 257 := by omega
                    subst b
                    exact cert_block_257 j
                ·
                  by_cases h258 : b ≤ 258
                  ·
                    have he : b = 258 := by omega
                    subst b
                    exact cert_block_258 j
                  ·
                    have he : b = 259 := by omega
                    subst b
                    exact cert_block_259 j
              ·
                by_cases h261 : b ≤ 261
                ·
                  by_cases h260 : b ≤ 260
                  ·
                    have he : b = 260 := by omega
                    subst b
                    exact cert_block_260 j
                  ·
                    have he : b = 261 := by omega
                    subst b
                    exact cert_block_261 j
                ·
                  by_cases h262 : b ≤ 262
                  ·
                    have he : b = 262 := by omega
                    subst b
                    exact cert_block_262 j
                  ·
                    have he : b = 263 := by omega
                    subst b
                    exact cert_block_263 j
          ·
            by_cases h272 : b ≤ 272
            ·
              by_cases h268 : b ≤ 268
              ·
                by_cases h266 : b ≤ 266
                ·
                  by_cases h265 : b ≤ 265
                  ·
                    by_cases h264 : b ≤ 264
                    ·
                      have he : b = 264 := by omega
                      subst b
                      exact cert_block_264 j
                    ·
                      have he : b = 265 := by omega
                      subst b
                      exact cert_block_265 j
                  ·
                    have he : b = 266 := by omega
                    subst b
                    exact cert_block_266 j
                ·
                  by_cases h267 : b ≤ 267
                  ·
                    have he : b = 267 := by omega
                    subst b
                    exact cert_block_267 j
                  ·
                    have he : b = 268 := by omega
                    subst b
                    exact cert_block_268 j
              ·
                by_cases h270 : b ≤ 270
                ·
                  by_cases h269 : b ≤ 269
                  ·
                    have he : b = 269 := by omega
                    subst b
                    exact cert_block_269 j
                  ·
                    have he : b = 270 := by omega
                    subst b
                    exact cert_block_270 j
                ·
                  by_cases h271 : b ≤ 271
                  ·
                    have he : b = 271 := by omega
                    subst b
                    exact cert_block_271 j
                  ·
                    have he : b = 272 := by omega
                    subst b
                    exact cert_block_272 j
            ·
              by_cases h276 : b ≤ 276
              ·
                by_cases h274 : b ≤ 274
                ·
                  by_cases h273 : b ≤ 273
                  ·
                    have he : b = 273 := by omega
                    subst b
                    exact cert_block_273 j
                  ·
                    have he : b = 274 := by omega
                    subst b
                    exact cert_block_274 j
                ·
                  by_cases h275 : b ≤ 275
                  ·
                    have he : b = 275 := by omega
                    subst b
                    exact cert_block_275 j
                  ·
                    have he : b = 276 := by omega
                    subst b
                    exact cert_block_276 j
              ·
                by_cases h278 : b ≤ 278
                ·
                  by_cases h277 : b ≤ 277
                  ·
                    have he : b = 277 := by omega
                    subst b
                    exact cert_block_277 j
                  ·
                    have he : b = 278 := by omega
                    subst b
                    exact cert_block_278 j
                ·
                  by_cases h279 : b ≤ 279
                  ·
                    have he : b = 279 := by omega
                    subst b
                    exact cert_block_279 j
                  ·
                    have he : b = 280 := by omega
                    subst b
                    exact cert_block_280 j
  let j : Fin 25 := ⟨i%25,Nat.mod_lt _ (by decide)⟩
  have hh := h (i/25) (by omega) j
  have he : 25*(i/25)+j.val = i := by dsimp [j]; omega
  rwa [he] at hh

end A077223

theorem OMA.solution : type_of% @OMA.S_oeis_a077223.main :=
  A077223.exact_target_from_checked A077223.all_checked
