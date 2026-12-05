import OMAStatements.S_oeis_a316472

open OMA.S_oeis_a316472 Nat

namespace BitPerm

-- Offset of the image in the same binary-length block.
private def put : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => if i%2=1 then i/2 else 2^k + put k (i/2)

private theorem put_lt : ∀ k i, i < 2^k → put k i < 2^k
  | 0, i, _ => by simp [put]
  | k+1, i, hi => by
    rw [pow_succ] at hi ⊢
    have h := put_lt k (i/2) (by omega)
    unfold put; split <;> omega

private theorem put_inj : ∀ k i j, i < 2^k → j < 2^k → put k i = put k j → i=j
  | 0, i, j, hi, hj, _ => by simp at hi hj; omega
  | k+1, i, j, hi, hj, h => by
    rw [pow_succ] at hi hj
    have ai : i/2 < 2^k := by omega
    have aj : j/2 < 2^k := by omega
    simp only [put] at h
    split_ifs at h <;> first
      | omega
      | have := put_inj k (i/2) (j/2) ai aj (by omega); omega

private theorem logBlock (k i : ℕ) (hi : i < 2^k) : (2^k+i).log2 = k := by
  have pos : 0 < 2^k := pow_pos (by decide) _
  apply (Nat.log2_eq_iff (by omega)).mpr
  rw [pow_succ]; omega

private def value (n : ℕ) : ℕ :=
  if n=0 then 0 else 2^n.log2 + put n.log2 (n-2^n.log2)

private theorem block (k i : ℕ) (hi : i < 2^k) :
    value (2^k+i) = 2^k + put k i := by
  have pos : 0 < 2^k := pow_pos (by decide) _
  simp [value,logBlock k i hi]

private theorem decompose {n : ℕ} (hn : 0<n) :
    ∃ k i : ℕ, i<2^k ∧ n=2^k+i := by
  have ⟨lo,hi⟩ := (Nat.log2_eq_iff hn.ne').mp (Eq.refl n.log2)
  rw [pow_succ] at hi
  exact ⟨n.log2,n-2^n.log2,by omega,by omega⟩

private theorem positive {n : ℕ} (hn : 0<n) : 0<value n := by
  obtain ⟨k,i,hi,rfl⟩ := decompose hn
  rw [block k i hi]; positivity

private theorem inject {u v : ℕ} (hu : 0<u) (hv : 0<v) (e : value u = value v) : u=v := by
  obtain ⟨k,i,hi,rfl⟩ := decompose hu
  obtain ⟨l,j,hj,rfl⟩ := decompose hv
  rw [block _ _ hi,block _ _ hj] at e
  have kl := congrArg Nat.log2 e
  rw [logBlock _ _ (put_lt _ _ hi),logBlock _ _ (put_lt _ _ hj)] at kl
  subst l; have := put_inj k i j hi hj (by omega); omega

private theorem changed_lt : ∀ k i, i < 2^k → changed k i < 2^k
  | 0, i, _ => by simp [changed]
  | k+1, i, hi => by
    rw [pow_succ] at hi ⊢
    simp only [changed]; split
    · omega
    · have := changed_lt k (i-2^k) (by omega); omega

private theorem posLow (k i : ℕ) (hi : i < 2^k) : position (k+1) i = 2*(2^k+i)+1 := by
  have pos : 0 < 2^k := pow_pos (by decide) _
  simp [position,changed,hi,logBlock _ _ hi]

private theorem posHigh (k i : ℕ) (hi : i < 2^k) :
    position (k+1) (2^k+i) = 2*position k i := by
  have h := changed_lt _ _ hi
  have w : (if changed k i=0 then 0 else (changed k i).log2+1) ≤ k := by
    split_ifs with e
    · omega
    · have := (Nat.log2_lt e).mpr h; omega
  simp only [position,changed,show ¬2^k+i < 2^k by omega, if_false, Nat.add_sub_cancel_left]
  rw [show k+1-(if changed k i=0 then 0 else (changed k i).log2+1) =
      (k-(if changed k i=0 then 0 else (changed k i).log2+1))+1 by omega, pow_succ]
  ring

private theorem inverse : ∀ k i, i < 2^k → ∃ j, j < 2^k ∧
    position k i = 2^k+j ∧ put k j = i
  | 0, i, hi => by
    have : i = 0 := by simpa using hi
    subst i; exact ⟨0, by decide⟩
  | k+1, i, hi => by
    rw [pow_succ] at hi ⊢
    by_cases lo : i < 2^k
    · refine ⟨2*i+1,by omega,?_,?_⟩
      · rw [posLow _ _ lo]; omega
      · simp [put]; omega
    · let t := i-2^k
      have ht : t<2^k := by dsimp [t]; omega
      have e : i=2^k+t := by dsimp [t]; omega
      obtain ⟨j,hj,hpos,hput⟩ := inverse k t ht
      refine ⟨2*j,by omega,?_,?_⟩
      · rw [e,posHigh _ _ ht,hpos]; omega
      · simp [put,hput,e]

private theorem hit (k i : ℕ) (hi : i < 2^k) : value (position k i) = 2^k+i := by
  obtain ⟨j,hj,e,h⟩ := inverse k i hi
  rw [e,block _ _ hj,h]

private theorem oddValue (k i : ℕ) (hi : i < 2^k) :
    value (2^(k+1)+(2*i+1)) = 2^(k+1)+i := by
  rw [block _ _ (by rw [pow_succ]; omega)]
  simp [put]; omega

private theorem evenValue (k i : ℕ) (hi : i < 2^k) :
    value (2^(k+1)+2*i) = 2^(k+1)+value (2^k+i) := by
  rw [block _ _ (by rw [pow_succ]; omega), block _ _ hi]
  simp [put]

-- Each completed shorter binary-length block exhausts its entire range.
private theorem earlier (k y : ℕ) (hy : 0<y) (h : y < 2^k) :
    ∃ j, 0 < j ∧ j < 2^k ∧ value j = y := by
  obtain ⟨l,t,ht,rfl⟩ := decompose hy
  obtain ⟨j,hj,e,hp⟩ := inverse l t ht
  refine ⟨2^l+j,by positivity,?_,by rw [block _ _ hj,hp]⟩
  have lt := (Nat.log2_lt hy.ne').mpr h
  rw [logBlock _ _ ht] at lt
  have bound : 2^(l+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) lt
  rw [pow_succ] at bound; omega

private theorem lowAnd (p k x : ℕ) (hp : p<2^k) :
    p &&& x = p &&& (x % 2^k) := by
  have h : p &&& x < 2^k := lt_of_le_of_lt Nat.and_le_left hp
  calc p &&& x = (p &&& x) % 2^k := (Nat.mod_eq_of_lt h).symm
       _ = _ := by rw [Nat.and_mod_two_pow, Nat.mod_eq_of_lt hp]

private theorem greedyValue : Greedy value := by
  refine ⟨rfl, ?_⟩
  intro n hn
  obtain ⟨l,j,hj,rfl⟩ := decompose hn
  refine ⟨⟨positive hn, fun u hu hlt same => (Nat.ne_of_lt hlt) (inject hu hn same), ?_⟩, ?_⟩
  · intro parity
    cases l with
    | zero => have : j=0 := by simpa using hj
              subst j; contradiction
    | succ k =>
      have bound := hj
      rw [pow_succ] at bound parity
      let i := j/2
      have hi : i < 2^k := by dsimp [i]; omega
      have ej : j=2*i := by dsimp [i]; omega
      rw [ej,evenValue k i hi,show (2^(k+1)+2*i)/2 = 2^k+i by rw [pow_succ]; omega]
      have hp : value (2^k+i) < 2^(k+1) := by
        rw [block _ _ hi,pow_succ]; have := put_lt _ _ hi; omega
      rw [lowAnd _ (k+1) _ hp, Nat.add_mod_left, Nat.mod_eq_of_lt hp, Nat.and_self]
  · intro y hy
    obtain ⟨hy,unused,parent⟩ := hy
    have floorBound : 2^l ≤ y := by
      by_contra! h
      obtain ⟨u,hu,hlt,e⟩ := earlier l y hy h
      exact unused u hu (by omega) e
    cases l with
    | zero =>
      have : j=0 := by simpa using hj
      subst j; exact floorBound
    | succ k =>
      have bound := hj
      rw [pow_succ] at bound
      let i := j/2
      have hi : i<2^k := by dsimp [i]; omega
      by_cases ev : j%2=0
      · have e : j=2*i := by dsimp [i]; omega
        rw [e, evenValue k i hi]
        have par := parent (by rw [pow_succ]; omega)
        rw [show (2^(k+1)+j)/2 = 2^k+i by rw [pow_succ]; omega] at par
        have hp : value (2^k+i) < 2^(k+1) := by
          rw [block _ _ hi, pow_succ]; have := put_lt _ _ hi; omega
        rw [lowAnd _ (k+1) _ hp] at par
        have p_le : value (2^k+i) ≤ y % 2^(k+1) := par ▸ Nat.and_le_right
        by_contra! bad
        have rem : y % 2^(k+1) = y-2^(k+1) := by
          let t := y-2^(k+1)
          have ht : t<2^(k+1) := by dsimp [t]; omega
          have add : y=2^(k+1)+t := by dsimp [t]; omega
          calc y % 2^(k+1) = (2^(k+1)+t) % 2^(k+1) := congrArg (· % _) add
               _ = t := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht]
        omega
      · have e : j=2*i+1 := by dsimp [i]; omega
        rw [e,oddValue k i hi]
        by_contra! bad
        let t := y-2^(k+1)
        have ht : t < i := by dsimp [t]; omega
        have add : 2^(k+1)+t=y := by dsimp [t]; omega
        exact unused (2^(k+1)+(2*t+1)) (by omega) (by omega)
          ((oddValue k t (by omega)).trans add)

private theorem unique {f g : ℕ → ℕ} (hf : Greedy f) (hg : Greedy g) : f=g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n; exact hf.1.trans hg.1.symm
    have hn : 0<n := by omega
    have parent := ih (n/2) (by omega)
    obtain ⟨ff,fLeast⟩ := hf.2 n hn
    obtain ⟨gg,gLeast⟩ := hg.2 n hn
    apply le_antisymm
    · apply fLeast
      exact ⟨gg.1, fun j hj lt => (ih j lt).symm ▸ gg.2.1 j hj lt,
        fun he => by simpa only [parent] using gg.2.2 he⟩
    · apply gLeast
      exact ⟨ff.1, fun j hj lt => (ih j lt) ▸ ff.2.1 j hj lt,
        fun he => by simpa only [← parent] using ff.2.2 he⟩

end BitPerm

theorem OMA.solution : type_of% @OMA.S_oeis_a316472.main :=
  ⟨BitPerm.value, BitPerm.greedyValue, fun _ hg => BitPerm.unique hg BitPerm.greedyValue, BitPerm.hit⟩
