import OMAReductions.R_oeis_a383442_R1

/-!
The table gives the first 1,024 visited positions of the triangular walk.
The checked state records the last integer and the bitset of used indices,
where the index order is the least-absolute-value order in the statement.
Each recorded move has triangular distance and every smaller index is rejected.
-/

open Set OMA.S_oeis_a383442

namespace TriangularTailCoverage

private theorem decode_surjective : Function.Surjective dec := by
  intro m
  by_cases pos : 0 < m
  · let n := m.toNat
    have eq : (n : ℤ) = m := Int.toNat_of_nonneg pos.le
    refine ⟨2*n-1,?_⟩
    unfold dec
    rw [if_pos (by omega : (2*n-1)%2=1)]
    omega
  · let n := (-m).toNat
    have eq : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    refine ⟨2*n,?_⟩
    unfold dec
    rw [if_neg (by omega : (2*n)%2≠1)]
    omega

private noncomputable def term (S : Set ℕ) (n : ℕ) : ℤ := (H S n).headD 0

private def eligible (S : Set ℕ) (n : ℕ) : Set ℕ :=
  {i | dec i ∉ H S n ∧ (dec i-term S n).natAbs ∈ S}

private noncomputable def nextIndex (S : Set ℕ) (n : ℕ) : ℕ := sInf (eligible S n)

private theorem term_next (S : Set ℕ) (n : ℕ) :
    term S (n+1) = dec (nextIndex S n) := by
  simp only [term,H,List.headD_cons,nextIndex,eligible]

private theorem eligible_nonempty {S : Set ℕ} (steps : S.Infinite) (n : ℕ) :
    (eligible S n).Nonempty := by
  let shift (a : ℕ) : ℤ := term S n+(a:ℤ)
  have inj : Function.Injective shift := by
    intro a b eq
    dsimp [shift] at eq
    omega
  have infinite : (shift '' S).Infinite := steps.image inj.injOn
  have finite : {m : ℤ | m ∈ H S n}.Finite := by
    simpa using (H S n).toFinset.finite_toSet
  obtain ⟨m,hm,fresh⟩ : ∃ m ∈ shift '' S, m ∉ H S n := by
    by_contra! bad
    exact infinite (finite.subset bad)
  obtain ⟨d,dist,rfl⟩ := hm
  obtain ⟨i,eq⟩ := decode_surjective (shift d)
  refine ⟨i,?_⟩
  change dec i ∉ H S n ∧ (dec i-term S n).natAbs ∈ S
  rw [eq]
  refine ⟨fresh,?_⟩
  simpa [shift] using dist

private theorem nextIndex_eligible {S : Set ℕ} (steps : S.Infinite) (n : ℕ) :
    nextIndex S n ∈ eligible S n := Nat.sInf_mem (eligible_nonempty steps n)

private theorem position_in_history (S : Set ℕ) {m n : ℕ} (le : m ≤ n) :
    term S m ∈ H S n := by
  induction le with
  | refl =>
    cases m <;> simp [term,H]
  | step _ ih =>
    rw [H]
    exact List.mem_cons_of_mem _ ih

private theorem history_position (S : Set ℕ) (n : ℕ) {x : ℤ} (h : x ∈ H S n) :
    ∃ m : ℕ, term S m = x := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simpa [term,H,eq_comm] using h
  | succ n ih =>
    rw [H,List.mem_cons] at h
    rcases h with head | rest
    · exact ⟨n+1,head.symm⟩
    · exact ih rest

private theorem different_positions {S : Set ℕ} (steps : S.Infinite) {i j : ℕ}
    (before : i < j) : term S i ≠ term S j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro same
  have ip := position_in_history S (by omega : i ≤ n)
  rw [same,term_next] at ip
  exact (nextIndex_eligible steps n).1 ip

private theorem nextIndex_injective {S : Set ℕ} (steps : S.Infinite) :
    Function.Injective (nextIndex S) := by
  intro i j eq
  have same : term S (i+1) = term S (j+1) := by
    rw [term_next,term_next,eq]
  rcases lt_trichotomy i j with low | eq | high
  · exact (different_positions steps (by omega : (i + 1) < (j + 1)) same).elim
  · exact eq
  · exact (different_positions steps (by omega : (j + 1) < (i + 1)) same.symm).elim

private theorem from_step_progression {S : Set ℕ} (steps : S.Infinite)
    (P : Set ℤ) (missing : (P ∩ (Set.range (term S))ᶜ).Finite)
    (reach : ∀ x : ℤ, {d : ℕ | d ∈ S ∧ x+(d:ℤ) ∈ P}.Infinite) :
    Function.Surjective (term S) := by
  intro x
  by_contra absent
  obtain ⟨i,code⟩ := decode_surjective x
  let shift (d : ℕ) : ℤ := x+(d:ℤ)
  have inj : Function.Injective shift := by
    intro a b eq
    dsimp [shift] at eq
    omega
  have infinite : (shift '' {d : ℕ | d ∈ S ∧ x+(d:ℤ) ∈ P}).Infinite :=
    (reach x).image inj.injOn
  have finiteStops : ((nextIndex S) ⁻¹' Set.Iio i).Finite :=
    (Set.finite_Iio i).preimage (nextIndex_injective steps).injOn
  apply infinite
  refine (missing.union (finiteStops.image (term S))).subset ?_
  rintro x' ⟨d,hd,rfl⟩
  by_cases visited : shift d ∈ Set.range (term S)
  · obtain ⟨n,atn⟩ := visited
    apply Or.inr
    refine ⟨n,?_,atn⟩
    have stillMissing : dec i ∉ H S n := by
      intro inH
      obtain ⟨k,fits⟩ := history_position S n inH
      exact absent ⟨k,fits.trans code⟩
    have eligibleHere : i ∈ eligible S n := by
      refine ⟨stillMissing,?_⟩
      rw [code,atn]
      have shape : x-shift d = -(d : ℤ) := by dsimp [shift]; ring
      rw [shape,Int.natAbs_neg,Int.natAbs_natCast]
      exact hd.1
    have le : nextIndex S n ≤ i := Nat.sInf_le eligibleHere
    have unequal : nextIndex S n ≠ i := by
      intro equal
      apply absent
      exact ⟨n+1, by rw [term_next,equal,code]⟩
    exact lt_of_le_of_ne le unequal
  · exact Or.inl ⟨hd.2,visited⟩

private def triangular (n : ℕ) : ℕ := n*(n+1)/2

private theorem triangular_rise : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun n => by
    unfold triangular
    have shape : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
    rw [shape]
    omega

private theorem twice_triangular (n : ℕ) : 2*triangular n = n*(n+1) := by
  obtain ⟨k,h⟩ := Nat.even_mul_succ_self n
  unfold triangular
  rw [h]
  omega

private theorem triangular_difference {s r : ℕ} (le : s ≤ r) :
    (r-s)*(r+s+1) = 2*(triangular r-triangular s) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show s+d-s=d by omega,Nat.mul_sub_left_distrib,twice_triangular,twice_triangular]
  have shape : (s+d)*(s+d+1) = s*(s+1)+d*(s+d+s+1) := by ring
  rw [shape]
  omega

private theorem triangular_distinct (k s r : ℕ) (lt : s < r) (size : r < 2^k) :
    triangular s % 2^k ≠ triangular r % 2^k := by
  intro equal
  have modEq : triangular s ≡ triangular r [MOD 2^k] := equal
  have dvd : (2:ℕ)^k ∣ triangular r-triangular s :=
    (Nat.modEq_iff_dvd' (triangular_rise lt).le).mp modEq
  have joined : (2:ℕ)^(k+1) ∣ (r-s)*(r+s+1) := by
    rw [triangular_difference lt.le,pow_succ']
    exact Nat.mul_dvd_mul_left 2 dvd
  have diffPos : 0 < r-s := by omega
  have ceiling : (2:ℕ)^(k+1) = 2*2^k := by rw [pow_succ']
  have odd : Odd (r-s) ∨ Odd (r+s+1) := by
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  rcases odd with diffOdd | sumOdd
  · have coprime := (Nat.coprime_two_left.mpr diffOdd).pow_left (k+1)
    have large := Nat.le_of_dvd (by omega : 0 < r+s+1) (coprime.dvd_of_dvd_mul_left joined)
    omega
  · have coprime := (Nat.coprime_two_left.mpr sumOdd).pow_left (k+1)
    have large := Nat.le_of_dvd diffPos (coprime.dvd_of_dvd_mul_right joined)
    omega

theorem triangular_mod_power (k : ℕ) (v : Fin ((2:ℕ)^k)) :
    ∃ r : Fin ((2:ℕ)^k), triangular r.val % (2^k) = v.val := by
  let f (r : Fin ((2:ℕ)^k)) : Fin ((2:ℕ)^k) :=
    ⟨triangular r.val % (2^k), Nat.mod_lt _ (by positivity)⟩
  have injective : Function.Injective f := by
    intro s r equal
    apply Fin.ext
    have residue := congrArg Fin.val equal
    change triangular s.val % 2^k = triangular r.val % 2^k at residue
    rcases lt_trichotomy s.val r.val with less | same | more
    · exact (triangular_distinct k s.val r.val less r.isLt residue).elim
    · exact same
    · exact (triangular_distinct k r.val s.val more s.isLt residue.symm).elim
  obtain ⟨r,same⟩ := (Finite.injective_iff_surjective.mp injective) v
  exact ⟨r,congrArg Fin.val same⟩


private def positiveMultiples (modulus : ℕ) (cut : ℤ) : Set ℤ :=
  {m : ℤ | cut < m ∧ m%(modulus : ℤ) = 0}

private theorem triangular_power_reach (e : ℕ) (cut x : ℤ) :
    {d : ℕ | d ∈ Tri ∧ x+(d:ℤ) ∈ positiveMultiples (2^e) cut}.Infinite := by
  let modulus : ℕ := 2^e
  have modulusPos : 0 < (modulus : ℤ) := by dsimp [modulus]; positivity
  let v := ((-x)%(modulus : ℤ)).toNat
  have castV : (v : ℤ) = (-x)%(modulus : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt modulusPos))
  have vBound : v < modulus := by
    exact_mod_cast (show (v : ℤ) < (modulus : ℤ) by
      rw [castV]
      exact Int.emod_lt_of_pos _ modulusPos)
  obtain ⟨r,hResidue⟩ := triangular_mod_power e (show Fin modulus from ⟨v,vBound⟩)
  change triangular r.val % modulus = v at hResidue
  let k := x.natAbs+cut.natAbs+1
  let t (n : ℕ) := r.val+2*modulus*(n+k)
  have stepPos : 0 < 2*modulus := by dsimp [modulus]; positivity
  have tRise : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    dsimp [t]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) stepPos) r.val
  have rise : StrictMono (fun n => triangular (t n)) := triangular_rise.comp tRise
  refine (Set.infinite_range_of_injective rise.injective).mono ?_
  rintro d ⟨n,rfl⟩
  have offsetBound : n+k ≤ 2*modulus*(n+k) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n+k) (show 1 ≤ 2*modulus by omega)
  have lowerNat : k ≤ t n := by
    calc
      k ≤ n+k := by omega
      _ ≤ 2*modulus*(n+k) := offsetBound
      _ ≤ t n := by dsimp [t]; omega
  have tPos : 1 ≤ t n := (show 1 ≤ k by dsimp [k]; omega).trans lowerNat
  refine ⟨⟨t n,tPos,rfl⟩,?_⟩
  have xLower : -(x.natAbs : ℤ) ≤ x := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le x
  have cutUpper : cut ≤ (cut.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact le_abs_self cut
  have tLower : (x.natAbs : ℤ)+(cut.natAbs : ℤ)+1 ≤ (t n : ℤ) := by
    exact_mod_cast (show x.natAbs+cut.natAbs+1 ≤ t n from lowerNat)
  have distLarge : t n ≤ triangular (t n) := by
    have product : t n * 2 ≤ t n * (t n+1) :=
      Nat.mul_le_mul_left (t n) (by omega)
    unfold triangular
    omega
  have distCast : (t n : ℤ) ≤ (triangular (t n) : ℤ) := by exact_mod_cast distLarge
  change cut < x+(triangular (t n) : ℤ) ∧
    (x+(triangular (t n) : ℤ))%(modulus : ℤ) = 0
  refine ⟨by omega,?_⟩
  let extra := (n+k)*(2*r.val+2*modulus*(n+k)+1)
  have shape : t n * (t n+1) = r.val*(r.val+1)+2*(modulus*extra) := by
    dsimp [t,extra]
    ring
  have dist : triangular (t n) = triangular r.val+modulus*extra := by
    unfold triangular
    rw [shape]
    omega
  have residue : triangular (t n)%modulus = v := by
    rw [dist,Nat.add_mul_mod_self_left]
    exact hResidue
  have converted : (triangular (t n) : ℤ)%(modulus : ℤ) = (v : ℤ) := by
    exact_mod_cast residue
  have neighbor : (triangular (t n) : ℤ) ≡ -x [ZMOD (modulus : ℤ)] :=
    converted.trans castV
  have shifted := (Int.ModEq.refl x).add neighbor
  simpa only [add_neg_cancel,Int.ModEq,Int.zero_emod] using shifted

theorem triangular_from_power_tail (e : ℕ) (cut : ℤ)
    (missed : {m : ℤ | cut < m ∧ m%((2^e : ℕ) : ℤ) = 0 ∧ ∀ n, a n ≠ m}.Finite) :
    ∀ m : ℤ, ∃ n, a n = m := by
  have infinite : Tri.Infinite := (triangular_power_reach e cut 0).mono fun _ h => h.1
  apply from_step_progression infinite (positiveMultiples (2^e) cut) _
    (triangular_power_reach e cut)
  have same : positiveMultiples (2^e) cut ∩ (Set.range (term Tri))ᶜ =
      {m : ℤ | cut < m ∧ m%((2^e : ℕ) : ℤ) = 0 ∧ ∀ n, a n ≠ m} := by
    ext m
    simp only [positiveMultiples,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_compl_iff,
      Set.mem_range,not_exists,term,a,and_assoc]
  rwa [same]

end TriangularTailCoverage

namespace OMA.R_oeis_a383442_R1_H1_R1

open OMA.S_oeis_a383442

private theorem dec_injective : Function.Injective dec := by
  intro i j equal
  unfold dec at equal
  split at equal <;> split at equal <;> omega

private theorem decode_range {m : ℤ} {limit : ℕ}
    (low : -(limit : ℤ) ≤ m) (high : m ≤ limit) :
    ∃ i ≤ 2*limit, dec i = m := by
  by_cases positive : 0 < m
  · let a := m.toNat
    have eq : (a : ℤ) = m := Int.toNat_of_nonneg positive.le
    refine ⟨2*a-1,by omega,?_⟩
    unfold dec
    rw [if_pos (by omega : (2*a-1)%2 = 1)]
    omega
  · let a := (-m).toNat
    have eq : (a : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    refine ⟨2*a,by omega,?_⟩
    unfold dec
    rw [if_neg (by omega : (2*a)%2 ≠ 1)]
    omega

private def triangularStep (d : ℕ) : Bool :=
  let t := (8*d+1).sqrt
  decide (0 < d ∧ t^2 = 8*d+1 ∧ t%2 = 1)

private theorem triangularStep_iff {d : ℕ} : triangularStep d = true ↔ d ∈ Tri := by
  simp only [triangularStep,decide_eq_true_eq,Tri,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨positive,square,odd⟩
    let t := (8*d+1).sqrt / 2
    have shape : (8*d+1).sqrt = 2*t+1 := by dsimp [t]; omega
    rw [shape] at square
    have twice : t*(t+1) = 2*d := by nlinarith only [square]
    have lower : 1 ≤ t := by
      by_contra! h
      rw [show t = 0 by omega] at twice
      omega
    exact ⟨t,lower,by omega⟩
  · rintro ⟨t,lower,rfl⟩
    let e := t*(t+1)
    have even : e%2 = 0 := by
      dsimp [e]
      rw [Nat.mul_mod t (t+1) 2,Nat.add_mod t 1 2]
      rcases (by omega : t%2 = 0 ∨ t%2 = 1) with h | h <;> simp [h]
    have half : 2*(e/2) = e := by omega
    have low : 2 ≤ e := by
      change 2 ≤ t*(t+1)
      exact Nat.mul_le_mul lower (show 2 ≤ t+1 by omega)
    have expanded : 8*(e/2)+1 = (2*t+1)^2 := by
      dsimp [e] at half ⊢
      nlinarith only [half]
    change 0 < e/2 ∧ (8*(e/2)+1).sqrt^2 = 8*(e/2)+1 ∧ (8*(e/2)+1).sqrt%2 = 1
    rw [expanded,Nat.sqrt_eq']
    exact ⟨by omega,rfl,by omega⟩

private structure WalkState where
  used : ℕ
  last : ℤ
deriving DecidableEq

private def valid (s : WalkState) (i : ℕ) : Bool :=
  !(s.used.testBit i) && triangularStep (dec i-s.last).natAbs

private def append (s : WalkState) (i : ℕ) : WalkState :=
  ⟨s.used ||| (1 <<< i),dec i⟩

private def checked_move (s : WalkState) (i : ℕ) : Bool :=
  valid s i && (List.range i).all (fun j => !valid s j)

private def replay (s : WalkState) : List ℕ → Option WalkState
  | [] => some s
  | i :: tail => if checked_move s i then replay (append s i) tail else none

private def Correct (s : WalkState) (n : ℕ) : Prop :=
  s.last = (H Tri n).headD 0 ∧
    ∀ i, s.used.testBit i = true ↔ dec i ∈ H Tri n

private theorem valid_iff {s : WalkState} {n i : ℕ} (good : Correct s n) :
    valid s i = true ↔ dec i ∉ H Tri n ∧ (dec i - (H Tri n).headD 0).natAbs ∈ Tri := by
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',triangularStep_iff,good.1]
  exact and_congr_left' (by rw [← good.2]; cases s.used.testBit i <;> simp)

private theorem step_correct {s : WalkState} {n i : ℕ} (good : Correct s n)
    (ok : checked_move s i = true) : Correct (append s i) (n+1) := by
  let eligible : Set ℕ := {j | dec j ∉ H Tri n ∧ (dec j - (H Tri n).headD 0).natAbs ∈ Tri}
  have checks : valid s i = true ∧ (List.range i).all (fun j => !valid s j) = true := by
    simpa only [checked_move,Bool.and_eq_true] using ok
  have member : i ∈ eligible := (valid_iff good).mp checks.1
  have minimal : ∀ j ∈ eligible, i ≤ j := by
    intro j hj
    by_contra! early
    have no := List.all_eq_true.mp checks.2 j (List.mem_range.mpr early)
    simp only [(valid_iff good).mpr hj,Bool.not_true,Bool.false_eq_true] at no
  have least : sInf eligible = i :=
    le_antisymm (csInf_le' member) (le_csInf ⟨i,member⟩ minimal)
  have next : H Tri (n+1) = dec i :: H Tri n := by
    rw [H]
    change dec (sInf eligible) :: H Tri n = dec i :: H Tri n
    rw [least]
  refine ⟨by simp [append,next],?_⟩
  intro j
  simp only [append,Nat.testBit_lor,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq,next,List.mem_cons,good.2]
  constructor
  · rintro (existing | rfl)
    · exact Or.inr existing
    · exact Or.inl rfl
  · rintro (equal | existing)
    · exact Or.inr (dec_injective equal.symm)
    · exact Or.inl existing

private theorem replay_sound {s result : WalkState} {rows : List ℕ} {n : ℕ}
    (good : Correct s n) (replayed : replay s rows = some result) :
    Correct result (n+rows.length) := by
  induction rows generalizing s n with
  | nil =>
    simp only [replay,Option.some.injEq] at replayed
    subst result
    simpa using good
  | cons i tail ih =>
    by_cases pass : checked_move s i = true
    · have next := step_correct good pass
      have rest : replay (append s i) tail = some result := by
        simpa only [replay,pass,if_true] using replayed
      simpa only [List.length_cons,Nat.add_right_comm,Nat.add_assoc] using ih next rest
    · simp [replay,pass] at replayed

private theorem start_correct : Correct ⟨1,0⟩ 0 := by
  refine ⟨by simp [H],?_⟩
  intro j
  have zero : dec 0 = 0 := by decide
  change (1 : ℕ).testBit j = true ↔ dec j ∈ H Tri 0
  rw [show (1 : ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]
  simp only [H,List.mem_singleton]
  rw [← zero,dec_injective.eq_iff]
  exact eq_comm

private theorem recorded_appears (n : ℕ) {m : ℤ} (recorded : m ∈ H Tri n) :
    ∃ k : ℕ, a k = m := by
  induction n with
  | zero =>
    have eq : m = 0 := by simpa [H] using recorded
    exact ⟨0,by simp [a,H,eq]⟩
  | succ n ih =>
    rw [H,List.mem_cons] at recorded
    rcases recorded with first | prior
    · exact ⟨n+1,by simpa [a,H] using first.symm⟩
    · exact ih prior


private def state0 : WalkState := ⟨1,0⟩

private def rows1 : List ℕ := [1,3,2,4,6,5,7,9,10,8,11,13,15,14,12,17,19,21,20,18,16,22,24,26,28,27,25,23,29,31,33,35,36,30,32,34,37,39,41,43,45,44,38,40,42,47,49,51]

private def state1 : WalkState := ⟨3025855999639551,26⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch1 : replay state0 rows1 = some state1 := by decide +kernel


private def rows2 : List ℕ := [53,55,54,48,46,52,50,56,58,60,62,64,66,65,59,57,63,61,67,69,71,73,75,77,78,72,70,68,74,76,79,81,83,85,87,89,91,90,84,82,80,86,88,93,95,97,99,101]

private def state2 : WalkState := ⟨3382052187327658911024407379967,51⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch2 : replay state1 rows2 = some state2 := by decide +kernel


private def rows3 : List ℕ := [103,105,104,92,94,96,98,100,102,107,109,111,113,115,117,119,120,108,106,112,110,116,114,125,123,121,118,124,122,128,126,132,130,136,134,137,131,129,127,133,135,141,139,145,143,149,147,153]

private def state3 : WalkState := ⟨12369596153166227982834007233761627892199981055,77⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch3 : replay state2 rows3 = some state3 := by decide +kernel


private def rows4 : List ℕ := [151,154,142,140,138,144,146,148,150,152,158,156,162,160,166,164,170,168,173,161,155,157,159,165,163,169,167,174,172,178,176,182,180,186,184,190,188,191,171,177,175,181,179,185,183,189,187,192]

private def state4 : WalkState := ⟨12554203470773361527671578846415332832204710888928069025791,-96⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch4 : replay state3 rows4 = some state4 := by decide +kernel


private def rows5 : List ℕ := [194,196,198,200,202,204,206,208,210,209,197,195,193,199,201,203,205,207,212,214,216,218,220,222,224,226,228,230,231,211,213,215,217,219,221,223,225,227,229,232,234,236,238,240,242,244,246,248]

private def state5 : WalkState := ⟨603088399275253044873623836757491038086082804206192717963211691724030083071,-124⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch5 : replay state4 rows5 = some state5 := by decide +kernel


private def rows6 : List ℕ := [250,252,253,233,235,237,239,241,243,245,247,249,251,254,256,258,260,262,264,266,268,270,272,274,276,275,255,257,259,261,263,265,267,269,271,273,278,280,282,284,286,288,290,292,294,296,298,300]

private def state6 : WalkState := ⟨2716048049390518624429972206190083665715245634988199961354000651298025472138794158461550591,-150⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch6 : replay state5 rows6 = some state6 := by decide +kernel


private def rows7 : List ℕ := [299,279,277,283,281,287,285,291,289,295,293,305,303,297,302,304,306,308,310,312,314,316,318,320,322,324,325,313,301,307,309,311,317,315,321,319,330,328,326,323,329,327,333,331,337,335,341,339]

private def state7 : WalkState := ⟨5975568980107188577385676084485341570144858885200256376315205296711991593812695022246637999626983047167,170⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch7 : replay state6 rows7 = some state7 := by decide +kernel


private def rows8 : List ℕ := [345,343,349,347,353,348,336,334,332,338,340,342,344,346,352,350,351,357,355,361,359,365,363,369,367,373,371,377,375,380,360,354,356,358,364,362,368,366,372,370,376,374,381,379,385,383,389,387]

private def state8 : WalkState := ⟨1683820108549045322587237104279574746201454482886296822450602850947063266328826109722156534486097566837595743023267839,194⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch8 : replay state7 rows8 = some state8 := by decide +kernel


private def rows9 : List ℕ := [393,391,397,395,401,399,405,403,408,378,384,382,388,386,392,390,396,394,400,398,404,402,409,407,413,411,417,415,421,419,425,423,429,427,433,431,437,432,412,406,418,416,410,422,420,414,426,424]

private def state9 : WalkState := ⟨395798598835746321204818624786425198665551392509897816105585960132737191689253057688956346471365924773402595364740359878586061029375,-212⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch9 : replay state8 rows9 = some state9 := by decide +kernel


private def rows10 : List ℕ := [430,428,434,435,441,439,445,443,449,447,453,451,457,455,461,459,465,463,466,436,438,440,442,444,446,448,450,452,454,456,458,460,462,464,470,468,474,472,478,476,482,480,486,484,490,488,494,492]

private def state10 : WalkState := ⟨68195637791527229319773167161349609201175416394964490351579440564956765274437056922200517065070354472849363339564521788660720143511608761498717913087,-246⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch10 : replay state9 rows10 = some state10 := by decide +kernel


private def rows11 : List ℕ := [498,493,473,467,469,471,477,475,481,479,485,483,489,487,499,497,491,500,502,496,495,501,503,505,507,509,511,513,515,517,519,521,523,525,527,528,508,506,504,510,512,514,516,518,520,522,524,526]

private def state11 : WalkState := ⟨1757388200993436087035366604564836663620975436836686184804982645551499054949799949343375268009332366074187855716219099657503228927927460816018951242525454630911,-263⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch11 : replay state10 rows11 = some state11 := by decide +kernel


private def rows12 : List ℕ := [529,531,533,535,537,539,541,543,545,547,549,551,553,555,557,559,561,560,530,532,534,536,538,540,542,544,546,548,550,552,554,556,558,563,565,567,569,571,573,575,577,579,581,583,585,587,589,591]

private def state12 : WalkState := ⟨10806030132326202395888117281351138272079270584353907720960611533904350096715280514438768909414585097862393686438886971870172499125245611037521793390587026103632089004557291487231,296⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch12 : replay state11 rows12 = some state12 := by decide +kernel


private def rows13 : List ℕ := [593,595,594,564,562,568,566,572,570,576,574,580,578,584,582,588,586,592,590,596,598,600,602,604,606,608,610,612,614,616,618,620,622,624,626,628,630,629,599,597,603,601,607,605,611,609,615,613]

private def state13 : WalkState := ⟨8168613390453785656544179480792602945395874851985707473441230347911025731123343189708269180437994128856114011703230667519478041673938954269380178494561664449376667501237013254796825348538367,307⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch13 : replay state12 rows13 = some state13 := by decide +kernel


private def rows14 : List ℕ := [619,617,623,621,627,625,631,633,635,637,639,641,643,645,647,649,651,653,655,657,659,661,663,665,666,636,634,632,638,640,642,644,646,648,650,652,654,656,658,660,662,664,667,669,671,673,675,677]

private def state14 : WalkState := ⟨836484325294741221108845456039329962472171076882683612880605705267736702548550954438660816354116637303500754695564909534992713534011397985396044675343491747164963224758563484196762169393476195609265307647,339⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch14 : replay state13 rows14 = some state14 := by decide +kernel


private def rows15 : List ℕ := [679,681,683,685,687,689,691,693,695,697,699,701,703,702,672,670,668,674,676,678,680,682,684,686,688,690,692,694,696,698,700,705,707,709,711,713,715,717,719,721,723,725,727,729,731,733,735,737]

private def state15 : WalkState := ⟨963930097933792297100220476844464923399289488128273607373658119651790325579655659457456062750978060492880276496624846665899035824689261082124177074806892616438521763759194962068143451934531677505092233194222417040761683967,369⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch15 : replay state14 rows15 = some state15 := by decide +kernel


private def rows16 : List ℕ := [739,741,740,710,704,706,708,714,712,718,716,722,720,726,724,730,728,734,732,738,736,742,744,746,748,750,752,754,756,758,760,762,764,766,768,770,772,774,776,778,780,779,749,743,745,747,753,751]

private def state16 : WalkState := ⟨11658375924288913193362531200420472592511653215287178380685356200695313032573540476870256600426351206828074037528455210267755438323853414404772027458409734236016131243863842329093843613608339213324835626723302271428110476913580873613311,376⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch16 : replay state15 rows16 = some state16 := by decide +kernel


private def rows17 : List ℕ := [757,755,761,759,765,763,769,767,773,771,777,775,781,783,785,787,789,791,793,795,797,799,801,803,805,807,809,811,813,815,817,819,820,790,784,782,788,786,792,794,796,798,800,802,804,806,808,810]

private def state17 : WalkState := ⟨11662303898991402086531468143157154117143805147663944845267771742712807016645135952034412747866741482075058470188629990073935946982641536570634866828678203103980061845309375350635456217433475434738761981501536579773161264791562030986555292219604991,-405⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch17 : replay state16 rows17 = some state17 := by decide +kernel


private def rows18 : List ℕ := [812,814,816,818,821,823,825,827,829,831,833,835,837,839,841,843,845,847,849,851,853,855,857,859,861,860,830,824,822,828,826,832,834,836,838,840,842,844,846,848,850,852,854,856,858,863,865,867]

private def state18 : WalkState := ⟨1322283924023714242104360062594654392469117593692686958908005063896240771861000042257361463455556605446094122290963803720191408941674481501207522586564673216027477023422090489141145678009275403181093396563844353739309893955262212243981837914731735857730391375871,434⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch18 : replay state17 rows18 = some state18 := by decide +kernel


private def rows19 : List ℕ := [869,871,873,875,877,879,881,883,885,887,889,891,893,895,897,899,901,903,902,872,866,864,862,868,870,876,874,880,878,884,882,888,886,892,890,896,894,900,898,904,906,908,910,912,914,916,918,920]

private def state19 : WalkState := ⟨11817838776242355342530599701907213852372458763184222936725878445099217652022203307671943335417666660508784123725003371063832907377782698909702808836108438044008613176627471939797016954265982789656413061116239376673603330118967543772973260238863662435483868230657572293272666111,-460⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch19 : replay state18 rows19 = some state19 := by decide +kernel


private def rows20 : List ℕ := [922,924,926,928,930,932,934,936,938,940,942,944,946,945,915,909,907,905,911,913,919,917,923,921,927,925,931,929,935,933,939,937,943,941,947,949,951,953,955,957,959,961,963,965,967,969,971,973]

private def state20 : WalkState := ⟨106444817301594074476490844854264722536877699293229843098479564426396292534846433994080090717030338456048317479582919101114782319623437126196705540063633985671677436308309017652913944579798777894700305357169913696898409734175912397742274994667681789919664092639797711796469206584959866563985407,487⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch20 : replay state19 rows20 = some state20 := by decide +kernel


private def rows21 : List ℕ := [975,977,979,981,983,985,987,989,990,948,950,952,954,956,958,960,962,964,966,968,970,972,974,976,978,980,982,984,986,988,991,993,995,997,999,1001,1003,1005,1007,1009,1011,1013,1015,1017,1019,1021,1023,1025]

private def state21 : WalkState := ⟨479384835977236177050552573285255880124429301292966711214896018600877635329908180998745211954716949947149676832360104590704079316124735280888378487481285917057769818408931095860274969698923275210549850296546934891580181083881440003289027106701536101115389204162244707386847007616753761489525304882692209246207,513⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch21 : replay state20 rows21 = some state21 := by decide +kernel


private def rows22 : List ℕ := [1027,1029,1031,1033,1035,1034,992,994,996,998,1000,1002,1004,1006,1008]

private def state22 : WalkState := ⟨674973852693720258684555577805543320773902603076466465130860191461568279061852537415391394296649961604874183323146941818804277148613985520416243088390414657827506050255560742524093576886538799915129191885103529168304173223031136584912831752572465000063630858957361752175261652645105224023317608606061954928214015,-504⟩

set_option maxRecDepth 11000 in
set_option maxHeartbeats 30000000 in
private theorem batch22 : replay state21 rows22 = some state22 := by decide +kernel


private theorem verified_trace : Correct state22 1023 := by
  have s0 : Correct state0 0 := start_correct
  have s1 : Correct state1 48 := replay_sound s0 batch1
  have s2 : Correct state2 96 := replay_sound s1 batch2
  have s3 : Correct state3 144 := replay_sound s2 batch3
  have s4 : Correct state4 192 := replay_sound s3 batch4
  have s5 : Correct state5 240 := replay_sound s4 batch5
  have s6 : Correct state6 288 := replay_sound s5 batch6
  have s7 : Correct state7 336 := replay_sound s6 batch7
  have s8 : Correct state8 384 := replay_sound s7 batch8
  have s9 : Correct state9 432 := replay_sound s8 batch9
  have s10 : Correct state10 480 := replay_sound s9 batch10
  have s11 : Correct state11 528 := replay_sound s10 batch11
  have s12 : Correct state12 576 := replay_sound s11 batch12
  have s13 : Correct state13 624 := replay_sound s12 batch13
  have s14 : Correct state14 672 := replay_sound s13 batch14
  have s15 : Correct state15 720 := replay_sound s14 batch15
  have s16 : Correct state16 768 := replay_sound s15 batch16
  have s17 : Correct state17 816 := replay_sound s16 batch17
  have s18 : Correct state18 864 := replay_sound s17 batch18
  have s19 : Correct state19 912 := replay_sound s18 batch19
  have s20 : Correct state20 960 := replay_sound s19 batch20
  have s21 : Correct state21 1008 := replay_sound s20 batch21
  have s22 : Correct state22 1023 := replay_sound s21 batch22
  exact s22

private theorem covered_bits :
    state22.used &&& ((2 : ℕ)^1009-1) = (2 : ℕ)^1009-1 := by decide +kernel

set_option maxRecDepth 18000 in
theorem within_range {m : ℤ} (low : -504 ≤ m) (high : m ≤ 504) :
    ∃ n : ℕ, a n = m := by
  obtain ⟨i,hi,decode⟩ := decode_range (limit := 504) low high
  let mask := (2 : ℕ)^1009-1
  have bit : mask.testBit i = true := by
    change ((2 : ℕ)^1009-1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have bitEqual : (state22.used &&& mask).testBit i = mask.testBit i :=
    congrArg (fun x => x.testBit i) covered_bits
  rw [Nat.testBit_land,bit,Bool.and_true] at bitEqual
  have occurs := (verified_trace.2 i).mp bitEqual
  rw [decode] at occurs
  exact recorded_appears _ occurs

/-- Only finitely many integers above 504 congruent to zero modulo 32 are missed. -/
def H1 : Prop := {m : ℤ | 504 < m ∧ m%32 = 0 ∧ ∀ n, a n ≠ m}.Finite

/-- Only finitely many integers above 504 congruent to 16 modulo 32 are missed. -/
def H2 : Prop := {m : ℤ | 504 < m ∧ m%32 = 16 ∧ ∀ n, a n ≠ m}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a383442_R1.H1 := by
  intro zero sixteen
  apply TriangularTailCoverage.triangular_from_power_tail 4 504
  change {m : ℤ | 504 < m ∧ m%16 = 0 ∧ ∀ n, a n ≠ m}.Finite
  refine (zero.union sixteen).subset ?_
  intro m hm
  rcases hm with ⟨large,multiple,missed⟩
  have residues : m%32 = 0 ∨ m%32 = 16 := by omega
  rcases residues with residue | residue
  · exact Or.inl ⟨large,residue,missed⟩
  · exact Or.inr ⟨large,residue,missed⟩

end OMA.R_oeis_a383442_R1_H1_R1

