import OMAStatements.S_oeis_a392241

namespace OMA.R_oeis_a392241_R1

open OMA.S_oeis_a392241

/-- Construct the candidate by excluding earlier nonsingleton products and the
three exceptional values. Certify its sampled ranks and exhibit an earlier
collision for each intermediate value the construction skipped. -/
def H1 : Prop :=
  let b (w : ℕ → ℕ+) (i j : ℕ) : ℕ+ := ∏ t ∈ Finset.Ico i j, w t
  let canon (w : ℕ → ℕ+) : Prop :=
    w 0 = 2 ∧
    (∀ n : Fin 999999999, w n < w (n.val+1)) ∧
    (∀ k ≤ 999999999, (w k : ℕ) ≠ 16 ∧ (w k : ℕ) ≠ 352 ∧ (w k : ℕ) ≠ 715) ∧
    (∀ i j k : ℕ, i+2 ≤ j → j ≤ k → k ≤ 999999999 → b w i j ≠ w k) ∧
    (∀ n : Fin 999999999, ∀ x : Fin (w (n.val+1) : ℕ), (w n : ℕ) < x.val →
      x.val = 16 ∨ x.val = 352 ∨ x.val = 715 ∨
      ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ n.val+1 ∧ (b w i j : ℕ) = x.val)
  ∃ w : ℕ → ℕ+, canon w ∧
    (w 9999999 : ℕ) = 10003376 ∧ (w 99999999 : ℕ) = 100010472 ∧
    (w 999999999 : ℕ) = 1000032642 ∧
    ∀ n : Fin 999999999, ∀ x : Fin (w (n.val+1) : ℕ), (w n : ℕ) < x.val →
      ∃ i j l : Fin (n.val+2), j < l ∧
        x.val * (b w i (n.val+1) : ℕ) = (b w j l : ℕ)

/-- Disjoint nonsingleton blocks of the candidate have different products.
The candidate is specified solely by its singleton exclusions and gaps. -/
def H2 : Prop :=
  let b (w : ℕ → ℕ+) (i j : ℕ) : ℕ+ := ∏ t ∈ Finset.Ico i j, w t
  let canon (w : ℕ → ℕ+) : Prop :=
    w 0 = 2 ∧
    (∀ n : Fin 999999999, w n < w (n.val+1)) ∧
    (∀ k ≤ 999999999, (w k : ℕ) ≠ 16 ∧ (w k : ℕ) ≠ 352 ∧ (w k : ℕ) ≠ 715) ∧
    (∀ i j k : ℕ, i+2 ≤ j → j ≤ k → k ≤ 999999999 → b w i j ≠ w k) ∧
    (∀ n : Fin 999999999, ∀ x : Fin (w (n.val+1) : ℕ), (w n : ℕ) < x.val →
      x.val = 16 ∨ x.val = 352 ∨ x.val = 715 ∨
      ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ n.val+1 ∧ (b w i j : ℕ) = x.val)
  ∀ w : ℕ → ℕ+, canon w → ∀ i j k l : ℕ,
    i+2 ≤ j → j ≤ k → k+2 ≤ l → l ≤ 1000000000 → b w i j ≠ b w k l

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392241.main := by
  classical
  intro h₁ h₂
  let block (word : ℕ → ℕ+) (i j : ℕ) : ℕ+ := ∏ t ∈ Finset.Ico i j, word t
  let append (s : ProductState) (q : ℕ+) : ProductState :=
    let fresh := s.endings.image (q * ·)
    ⟨q, insert 1 fresh, s.used ∪ fresh.image (fun p : ℕ+ => (p : ℕ))⟩
  let Matches (s : ProductState) (word : ℕ → ℕ+) (n : ℕ) : Prop :=
    s.last = (word n : ℕ) ∧
    (∀ q, q ∈ s.endings ↔ ∃ i ≤ n+1, q = block word i (n+1)) ∧
    ∀ z, z ∈ s.used ↔ ∃ i j, i < j ∧ j ≤ n+1 ∧ z = (block word i j : ℕ)
  let DisjointProducts (word : ℕ → ℕ+) (N : ℕ) : Prop :=
    ∀ i j k l : ℕ, i < j → j ≤ k → k < l → l ≤ N+1 → block word i j ≠ block word k l
  have block_succ (word : ℕ → ℕ+) {i j : ℕ} (h : i ≤ j) :
      block word i (j+1) = word j * block word i j := by
    unfold block
    rw [Finset.prod_Ico_succ_top h, mul_comm]
  have block_self (word : ℕ → ℕ+) (i : ℕ) : block word i i = 1 := by
    simp [block]
  have extend_eq_append (s : ProductState) (q : ℕ+)
      (hq : admissible s q) (minimal : ∀ k < (q : ℕ), ¬ admissible s k) :
      extend s = append s q := by
    classical
    let hx : ∃ k, admissible s k := ⟨q,hq⟩
    have he : Nat.find hx = (q : ℕ) :=
      le_antisymm (Nat.find_min' hx hq) (by
        by_contra! h; exact minimal _ h (Nat.find_spec hx))
    have pos : 0 < Nat.find hx := by rw [he]; exact q.2
    calc
      extend s = append s ⟨Nat.find hx,pos⟩ := by
        unfold extend append
        dsimp only
        congr 1
        ext t
        simp
        refine or_congr Iff.rfl ⟨?_,?_⟩
        · rintro ⟨_,hs⟩
          obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hs
          exact ⟨a,ha,congrArg Subtype.val ea⟩
        · rintro ⟨a,ha,e⟩
          have ht : 0 < t := by rw [← e]; exact PNat.pos _
          exact ⟨ht, Finset.mem_image.mpr ⟨a,ha,Subtype.ext e⟩⟩
      _ = append s q := congrArg (append s) (Subtype.ext he)
  have initial {word : ℕ → ℕ+} (h : word 0 = 2) : Matches (after 0) word 0 := by
    refine ⟨by simp [after,h], ?_, ?_⟩
    · intro q
      change q ∈ ({1,2} : Finset ℕ+) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, (block_self word 1).symm⟩
        · exact ⟨0, by decide, by simp [block_succ word (le_refl 0), block_self, h]⟩
      · rintro ⟨i,hi,rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> simp [block_succ word (le_refl 0), block_self, h]
    · intro z
      change z ∈ ({2} : Finset ℕ) ↔ _
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨0,1,by decide,by decide,by simp [block_succ word (le_refl 0), block_self, h]⟩
      · rintro ⟨i,j,hl,hj,rfl⟩
        have : i = 0 := by omega
        have : j = 1 := by omega
        subst i; subst j
        simp [block_succ word (le_refl 0), block_self, h]
  have append_matches {s : ProductState} {word : ℕ → ℕ+} {n : ℕ}
      (h : Matches s word n) : Matches (append s (word (n+1))) word (n+1) := by
    let q := word (n+1)
    have suffix (x : ℕ+) : x ∈ s.endings.image (q * ·) ↔
        ∃ i ≤ n+1, x = block word i (n+1+1) := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨i,hi,rfl⟩ := (h.2.1 v).mp hv
        exact ⟨i,hi,(block_succ word hi).symm⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨block word i (n+1), (h.2.1 _).mpr ⟨i,hi,rfl⟩, (block_succ word hi).symm⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro x
      change x ∈ insert 1 (s.endings.image (q * ·)) ↔ _
      rw [Finset.mem_insert, suffix]
      constructor
      · rintro (rfl | ⟨i,hi,he⟩)
        · exact ⟨n+1+1,le_rfl,(block_self word _).symm⟩
        · exact ⟨i,by omega,he⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases he : i = n+1+1
        · exact Or.inl (he ▸ block_self word _)
        · exact Or.inr ⟨i,by omega,rfl⟩
    · intro z
      change z ∈ s.used ∪ (s.endings.image (q * ·)).image (fun p : ℕ+ => (p : ℕ)) ↔ _
      rw [Finset.mem_union, h.2.2, Finset.mem_image]
      constructor
      · rintro (⟨i,j,hl,hj,rfl⟩ | ⟨v,hv,rfl⟩)
        · exact ⟨i,j,hl,by omega,rfl⟩
        · obtain ⟨i,hi,rfl⟩ := (suffix v).mp hv
          exact ⟨i,n+1+1,by omega,le_rfl,rfl⟩
      · rintro ⟨i,j,hl,hj,rfl⟩
        by_cases e : j = n+1+1
        · subst j
          exact Or.inr ⟨block word i _, (suffix _).mpr ⟨i,by omega,rfl⟩,rfl⟩
        · exact Or.inl ⟨i,j,hl,by omega,rfl⟩
  have joinBlocks (word : ℕ → ℕ+) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
      block word i j * block word j k = block word i k := Finset.prod_Ico_consecutive word h h'
  have nonempty_gt_one {word : ℕ → ℕ+} {N i j : ℕ}
      (two : ∀ t ≤ N, 1 < word t) (h : i < j) (bound : j ≤ N+1) :
      1 < block word i j := by
    apply Finset.one_lt_prod
    · intro t ht
      exact two t (by have := (Finset.mem_Ico.mp ht).2; omega)
    · exact ⟨i, Finset.mem_Ico.mpr ⟨le_rfl,h⟩⟩
  have grows_at_end {word : ℕ → ℕ+} {N i j k : ℕ}
      (two : ∀ t ≤ N, 1 < word t) (hij : i ≤ j) (hjk : j < k) (endBound : k ≤ N+1) :
      block word i j < block word i k := by
    rw [← joinBlocks word hij hjk.le]
    exact lt_mul_of_one_lt_right' _ (nonempty_gt_one two hjk endBound)
  have different_starts {word : ℕ → ℕ+} {N i j u v : ℕ} (two : ∀ t ≤ N, 1 < word t)
      (dis : DisjointProducts word N) (hi : i < j) (hu : u < v) (start : i < u)
      (endj : j ≤ N+1) (endv : v ≤ N+1) : block word i j ≠ block word u v := by
    intro eqn
    by_cases separated : j ≤ u
    · exact dis i j u v hi separated hu endv eqn
    by_cases nested : v ≤ j
    · have lhs : block word u v < block word i v := by
        rw [← joinBlocks word start.le hu.le]
        exact lt_mul_of_one_lt_left' _ (nonempty_gt_one two start (by omega))
      have rhs : block word i v ≤ block word i j := by
        rw [← joinBlocks word (by omega : i ≤ v) nested]
        exact le_mul_of_one_le_right' one_le
      exact (ne_of_lt (lhs.trans_le rhs)) eqn.symm
    · have ulej := Nat.le_of_lt (Nat.lt_of_not_ge separated)
      have jlev := Nat.le_of_lt (Nat.lt_of_not_ge nested)
      rw [← joinBlocks word start.le ulej, ← joinBlocks word ulej jlev,
        mul_comm (block word u j) (block word j v)] at eqn
      exact dis i u j v start ulej (by omega) endv (mul_right_cancel eqn)
  have distinct_of_disjoint {word : ℕ → ℕ+} {N : ℕ} (two : ∀ t ≤ N, 1 < word t)
      (dis : DisjointProducts word N) (i j u v : Fin (N+2)) (ij : i < j) (uv : u < v)
      (eqn : block word i j = block word u v) : i = u ∧ j = v := by
    have ij' : i.val < j.val := ij
    have uv' : u.val < v.val := uv
    have bj : j.val ≤ N+1 := Nat.le_of_lt_succ j.isLt
    have bv : v.val ≤ N+1 := Nat.le_of_lt_succ v.isLt
    rcases lt_trichotomy i.val u.val with h|h|h
    · exact False.elim (different_starts two dis ij' uv' h bj bv eqn)
    · obtain rfl : i = u := Fin.ext h
      refine ⟨rfl, Fin.ext ?_⟩
      rcases lt_trichotomy j.val v.val with e|e|e
      · exact False.elim ((ne_of_lt (grows_at_end two ij'.le e bv)) eqn)
      · exact e
      · exact False.elim ((ne_of_lt (grows_at_end two uv'.le e bj)) eqn.symm)
    · exact False.elim (different_starts two dis uv' ij' h bv bj eqn.symm)
  have matchState {word : ℕ → ℕ+} {N : ℕ}
      (first : word 0 = 2) (increasing : ∀ n : Fin N, word n < word (n.val+1))
      (distinct : ∀ i j u v : Fin (N+2), i < j → u < v →
        block word i j = block word u v → i = u ∧ j = v)
      (skipped : ∀ n : Fin N, ∀ k : Fin (word (n.val+1) : ℕ), (word n : ℕ) < k →
        ∃ i j l : Fin (n.val+2), j < l ∧
        k.val * (block word i (n.val+1) : ℕ) = (block word j l : ℕ)) :
      ∀ n ≤ N, Matches (after n) word n := by
    intro n
    induction n with
    | zero => exact fun _ => initial first
    | succ n ih =>
      intro within
      have hn : n < N := by omega
      have old := ih (by omega)
      let index : Fin N := ⟨n, hn⟩
      have increase : (word n : ℕ) < (word (n+1) : ℕ) := increasing index
      have good : admissible (after n) (word (n+1)) := by
        refine ⟨old.1 ▸ increase, ?_⟩
        intro p hp collision
        obtain ⟨i,hi,rfl⟩ := (old.2.1 p).mp hp
        obtain ⟨u,v,hu,hv,eq⟩ := (old.2.2 _).mp collision
        have e : block word i (n+1+1) = block word u v := by
          rw [block_succ word hi]
          exact Subtype.ext eq
        have impossible := (distinct ⟨i,by omega⟩ ⟨n+1+1,by omega⟩
          ⟨u,by omega⟩ ⟨v,by omega⟩ (show i < n+1+1 by omega) hu e).2
        have : n+1+1 = v := congrArg Fin.val impossible
        omega
      have minimal (k : ℕ) (hk : k < (word (n+1) : ℕ)) : ¬ admissible (after n) k := by
        rintro ⟨hgt,ad⟩
        rw [old.1] at hgt
        obtain ⟨i,j,l,hj,he⟩ := skipped index ⟨k,hk⟩ hgt
        apply ad (block word i (n+1)) ((old.2.1 _).mpr ⟨i,by exact Nat.le_of_lt_succ i.isLt,rfl⟩)
        exact (old.2.2 _).mpr ⟨j,l,hj,Nat.le_of_lt_succ l.isLt,he⟩
      change Matches (extend (after n)) word (n+1)
      rw [extend_eq_append (after n) (word (n+1)) good minimal]
      exact append_matches old
  obtain ⟨word, canon, h₇, h₈, h₉, skipped⟩ := h₁
  have big := h₂ word canon
  obtain ⟨first, inc, _, nonsingleton, _⟩ := canon
  have mono (i j : ℕ) (hij : i < j) (hj : j ≤ 999999999) : word i < word j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step : word j < word (j+1) := inc ⟨j,by omega⟩
      by_cases e : i = j
      · subst i; exact step
      · exact (ih (by omega) (by omega)).trans step
  have two (i : ℕ) (bound : i ≤ 999999999) : 1 < word i := by
    have start : 1 < word 0 := by rw [first]; decide
    by_cases e : i = 0
    · simpa [e] using start
    · exact start.trans (mono 0 i (by omega) bound)
  have singleton (i : ℕ) : block word i (i+1) = word i := by
    rw [block_succ word le_rfl, block_self, mul_one]
  have dis : DisjointProducts word 999999999 := by
    intro i j k l hi sep hk bound
    by_cases left : j = i+1
    · subst j
      have nearer := mono i k (by omega) (by omega)
      have e : block word k (k+1) * block word (k+1) l = block word k l :=
        joinBlocks word (by omega) (by omega)
      rw [singleton, ← e, singleton]
      exact ne_of_lt (nearer.trans_le (le_mul_of_one_le_right' one_le))
    · by_cases right : l = k+1
      · subst l
        rw [singleton]
        exact nonsingleton i j k (by omega) sep (by omega)
      · exact big i j k l (by omega) sep (by omega) bound
  have matched := matchState first inc (distinct_of_disjoint two dis) skipped
  change (after 9999999).last = _ ∧ (after 99999999).last = _ ∧ (after 999999999).last = _
  exact ⟨(matched 9999999 (by decide)).1.trans h₇, (matched 99999999 (by decide)).1.trans h₈,
    (matched 999999999 le_rfl).1.trans h₉⟩

end OMA.R_oeis_a392241_R1
