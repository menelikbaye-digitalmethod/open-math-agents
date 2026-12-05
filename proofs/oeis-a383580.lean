import OMAStatements.S_oeis_a383580

/-!
A counterexample to the proposed formula for OEIS A383580 at 22 uses.
The four weights 40, 53, 3465 and 3767 cover every integer through 37913.
The proposed maximum over the twenty-two polynomial values is 37895.
Credit: @jh005479-sudo.
-/

namespace SignedWeightMask

/-- A bitwise union of shifted copies of a mask. -/
def shiftUnion (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | s :: ss => (mask <<< s) ||| shiftUnion mask ss

theorem shiftUnion_test (mask j : ℕ) (ss : List ℕ) :
    (shiftUnion mask ss).testBit j = true ↔
      ∃ s ∈ ss, ∃ k, mask.testBit k = true ∧ k+s=j := by
  induction ss with
  | nil => simp [shiftUnion]
  | cons a ss ih =>
    simp only [shiftUnion, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨ha,hm⟩ | ⟨s,hs,k,hk,he⟩)
      · exact ⟨a,Or.inl rfl,j-a,hm,by omega⟩
      · exact ⟨s,Or.inr hs,k,hk,he⟩
    · rintro ⟨s,rfl|hs,k,hk,he⟩
      · left; refine ⟨by omega,?_⟩; rwa [show j-s=k by omega]
      · right; exact ⟨s,hs,k,hk,he⟩

/-- At layer n, bit j represents the signed total j−nD. Index shifts are
nonnegative when each permitted one-use move lies in [−D,D]. -/
def maskAt (shifts : List ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => shiftUnion (maskAt shifts n) shifts

def offsets (D : ℕ) (moves : List ℤ) : List ℕ :=
  moves.map (fun z => ((D:ℤ)+z).toNat)

private theorem walk_nonneg (D : ℕ) (xs : List ℤ) (h : ∀ z ∈ xs, -(D:ℤ) ≤ z) :
    0 ≤ (xs.length:ℤ)*D + xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have lower := h x (by simp)
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, add_mul, one_mul]
    linarith

theorem signed_mask (D : ℕ) (moves : List ℤ) (low : ∀ z ∈ moves, -(D:ℤ)≤z)
    (n j : ℕ) :
    (maskAt (offsets D moves) n).testBit j=true ↔ ∃ xs : List ℤ,
       xs.length=n ∧ (∀ x ∈ xs, x∈moves) ∧ (n:ℤ)*D+xs.sum=(j:ℤ) := by
  induction n generalizing j with
  | zero =>
    rw [maskAt,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨[],by simp⟩
    · rintro ⟨ls,e,_,eq⟩; have := List.length_eq_zero_iff.mp e; subst ls; simpa using eq.symm
  | succ n ih =>
    rw [maskAt,shiftUnion_test]
    constructor
    · rintro ⟨s,hs,k,hk,eq⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
      obtain ⟨xs,hl,mem,sm⟩ := (ih k).mp hk
      have nonneg := low z hz
      have eb := congrArg (fun a : ℕ => (a:ℤ)) eq
      simp only [Nat.cast_add, Int.toNat_of_nonneg (show 0≤(D:ℤ)+z by linarith)] at eb
      refine ⟨z::xs,by simp [hl],?_,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl|h
        · exact hz
        · exact mem a h
      · simp only [Nat.cast_succ,add_mul,one_mul,List.sum_cons]; linarith
    · rintro ⟨ls,hl,mem,sm⟩
      cases ls with
      | nil => simp at hl
      | cons z xs =>
        have hz := mem z (by simp)
        have hxs : ∀ x ∈ xs, x ∈ moves := fun x hx => mem x (List.mem_cons_of_mem z hx)
        have hl' : xs.length=n := by simpa using hl
        have nonneg := walk_nonneg D xs (fun x hx => low x (hxs x hx))
        rw [hl'] at nonneg
        let k := ((n:ℤ)*D + xs.sum).toNat
        have ek : (k:ℤ)=(n:ℤ)*D+xs.sum := Int.toNat_of_nonneg nonneg
        have ez : (Int.toNat ((D:ℤ)+z):ℤ)=(D:ℤ)+z := Int.toNat_of_nonneg (by have := low z hz; linarith)
        refine ⟨((D:ℤ)+z).toNat,List.mem_map.mpr ⟨z,hz,rfl⟩,k,(ih k).mpr ⟨xs,hl',hxs,ek.symm⟩,?_⟩
        simp only [Nat.cast_succ,add_mul,one_mul,List.sum_cons] at sm
        omega

def fourMoves (a b c d : ℤ) : List ℤ := [0, a, -a, b, -b, c, -c, d, -d]

theorem coefficients_of_walk (a b c d : ℤ) (xs : List ℤ)
    (allowed : ∀ u ∈ xs, u ∈ fourMoves a b c d) :
    ∃ x y z w : ℤ, x*a+y*b+z*c+w*d=xs.sum ∧ |x|+|y|+|z|+|w|≤xs.length := by
  induction xs with
  | nil => exact ⟨0,0,0,0,by simp⟩
  | cons u xs ih =>
    obtain ⟨x,y,z,w,sm,sz⟩ := ih (fun t ht => allowed t (List.mem_cons_of_mem u ht))
    have h := allowed u (by simp)
    simp only [fourMoves,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨x,y,z,w,by simp [sm],by simp; omega⟩
    all_goals simp only [List.sum_cons, List.length_cons, Nat.cast_succ]
    · refine ⟨x+1,y,z,w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le x (1:ℤ),show |(1:ℤ)|=1 by decide]
    · refine ⟨x+(-1),y,z,w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le x (-1:ℤ),show |(-1:ℤ)|=1 by decide]
    · refine ⟨x,y+1,z,w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le y (1:ℤ),show |(1:ℤ)|=1 by decide]
    · refine ⟨x,y+(-1),z,w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le y (-1:ℤ),show |(-1:ℤ)|=1 by decide]
    · refine ⟨x,y,z+1,w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le z (1:ℤ),show |(1:ℤ)|=1 by decide]
    · refine ⟨x,y,z+(-1),w,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le z (-1:ℤ),show |(-1:ℤ)|=1 by decide]
    · refine ⟨x,y,z,w+1,by rw [←sm]; ring,?_⟩
      linarith [abs_add_le w (1:ℤ),show |(1:ℤ)|=1 by decide]
    · refine ⟨x,y,z,w+(-1),by rw [←sm]; ring,?_⟩
      linarith [abs_add_le w (-1:ℤ),show |(-1:ℤ)|=1 by decide]


def witnessMask : ℕ := maskAt (offsets 3767 (fourMoves 40 53 3465 3767)) 22

/-- The offset is 22 times 3767. The next bit after the consecutive ones is zero. -/
theorem interval_bits : (witnessMask >>> 82874) % (2^37915) = 2^37914-1 := by
  decide +kernel

theorem witness_covers (m : ℕ) (hm : m ≤ 37913) :
    ∃ x y z w : ℤ, x*40+y*53+z*3465+w*3767=m ∧ |x|+|y|+|z|+|w|≤22 := by
  have e := congrArg (fun t : ℕ => t.testBit m) interval_bits
  have bit : witnessMask.testBit (82874+m) = true := by
    simpa [Nat.testBit_mod_two_pow, show m<37915 by omega, show m<37914 by omega] using e
  have low : ∀ t ∈ fourMoves 40 53 3465 3767, -(3767:ℤ)≤t := by
    intro t ht
    simp only [fourMoves,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨xs,hl,mem,sm⟩ := (signed_mask 3767 _ low 22 (82874+m)).mp bit
  obtain ⟨x,y,z,w,eq,sz⟩ := coefficients_of_walk _ _ _ _ xs mem
  refine ⟨x,y,z,w,?_,?_⟩
  · omega
  · simpa [hl] using sz

end SignedWeightMask

open OMA.S_oeis_a383580

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383580.main) := by
  intro conjecture
  have claimed := conjecture 22 (by decide)
  have polynomial : (Finset.range 22).sup (fun m => (P 22 m).toNat) = 37895 := by decide +kernel
  have value : sSup (S 22) = 37895 := claimed.trans polynomial
  have bounded : BddAbove (S 22) := by
    by_contra h
    have zero : sSup (S 22) = 0 := Nat.sSup_of_not_bddAbove h
    omega
  have member : 37913 ∈ S 22 := ⟨40,53,3465,3767,SignedWeightMask.witness_covers⟩
  have lower := le_csSup bounded member
  omega
