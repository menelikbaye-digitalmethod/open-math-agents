import OMAReductions.R_oeis_a306589_R1

/-!
# `a 6 = 27438` (step `oeis-a306589.R1.H2`)

The reduction `oeis-a306589.R1` splits the merged problem `oeis-a306589` into its two
conjuncts. This file reuses the merged proof of the whole problem
(`proofs/oeis-a306589.lean`, by @my-other-github-account; replay at
https://github.com/my-other-github-account/oeis-a306589-proof) verbatim, and takes the
conjunct `a 6 = 27438`.
-/
-- Credit: @my-other-github-account. Conjecture: Eric Rowland. Statement: @max-otc.
-- Proof and replay: https://github.com/my-other-github-account/oeis-a306589-proof
open OMA.S_oeis_a306589
namespace A306
private def foldBits (xs : List ℕ) : ℕ := xs.foldr (· ||| ·) 0
private theorem bitFold (xs : List ℕ) (i : ℕ) : (foldBits xs).testBit i = true ↔ ∃ x ∈ xs, Nat.testBit x i = true := by
  induction xs with
  | nil => simp [foldBits]
  | cons a l ih => change (a ||| foldBits l).testBit i = true ↔ _; simp [Nat.testBit_or, ih]
private def posTerms := (List.range 17).flatMap fun e => [2^e,3^e] |>.filter (· ≤ 65536)
private theorem goodTerm (t : ℕ) (h : t ∈ posTerms) : IsTerm t ∧ IsTerm (-(t : ℤ)) := by
  simp [posTerms] at h
  obtain ⟨e, he, h⟩ := h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> refine ⟨e, ?_⟩ <;> push_cast <;> tauto
private def up : ℕ → ℕ
| 0 => 1 <<< 65536
| k+1 => let u := up k; foldBits (u :: posTerms.map (fun t => (u <<< t) ||| (u >>> t)))
private theorem up_ok (k i : ℕ) (h : (up k).testBit i = true) : ∃ j ≤ k, Reach j ((i:ℤ)-65536) := by
  induction k generalizing i with
  | zero =>
    change (Nat.testBit (1 <<< 65536) i) = true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
    have := of_decide_eq_true ha
    exact ⟨0,by omega,by change (i:ℤ)-65536=0; omega⟩
  | succ k ih =>
    obtain ⟨s,hs,hb⟩ := (bitFold _ i).mp h
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨j,hj,hr⟩ := ih i hb; exact ⟨j,by omega,hr⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq] at hb
    rcases hb with ⟨hle,hb⟩ | hb
    · obtain ⟨j,hj,hr⟩ := ih _ hb
      exact ⟨j+1,by omega, t,(goodTerm _ ht).1,by convert hr using 1 <;> omega⟩
    · obtain ⟨j,hj,hr⟩ := ih _ hb
      exact ⟨j+1,by omega,-(t:ℤ),(goodTerm _ ht).2,by convert hr using 1 <;> omega⟩
private def mask (n : ℕ) := (1 <<< n)-1
private theorem interval {k n : ℕ} (hc : ((up k >>> 65536) &&& mask n) = mask n) {i : ℕ} (hi : i < n) : ∃ j ≤ k, Reach j i := by
  have hm : (mask n).testBit i = true := by simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi]
  have hh := congrArg (fun u : ℕ => u.testBit i) hc
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,hm,Bool.and_true] at hh
  simpa using up_ok k _ hh
set_option maxRecDepth 12000 in
private theorem upper4 {i : ℕ} (hi : i < 2581) : ∃ j ≤ 4, Reach j i := interval (k := 4) (n := 2581) (by rfl) hi
set_option maxRecDepth 12000 in
private theorem upper5 {i : ℕ} (hi : i < 27438) : ∃ j ≤ 5, Reach j i := interval (k := 5) (n := 27438) (by rfl) hi
private def M : ℤ := 10087262640
private def orb (b : ℤ) := (List.range 42).map (fun i => b^i % M)
private theorem inOrb (b : ℤ) (h : (orb b).all (fun x => decide ((x*b%M) ∈ orb b)) = true) (e : ℕ) : b^e % M ∈ orb b := by
  induction e with
  | zero => exact List.mem_map.mpr ⟨0, by decide, rfl⟩
  | succ e ih =>
    have hh := of_decide_eq_true (List.all_eq_true.mp h _ ih)
    rw [pow_succ]; convert hh using 1; exact ((show b^e ≡ b^e % M [ZMOD M] by simp [Int.ModEq]).mul_right b).eq 
private def rs : List ℤ := (0 :: ((orb 2 ++ orb 3).flatMap fun x => [x, -x%M])).eraseDups
private theorem inRs {t : ℤ} (h : IsTerm t) : t % M ∈ rs := by
  have h2 := inOrb 2 (by decide_cbv)
  have h3 := inOrb 3 (by decide_cbv)
  obtain ⟨e,he⟩ := h
  have go {b : ℤ} (hb : b%M ∈ orb 2 ++ orb 3) : b%M ∈ rs ∧ -b%M ∈ rs := by
    simp only [rs,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]; constructor
    · exact Or.inr ⟨_,hb,by simp⟩
    · exact Or.inr ⟨_,hb,by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr ((show b ≡ b%M [ZMOD M] by simp [Int.ModEq]).neg.eq)⟩
  rcases he with rfl|rfl|rfl|rfl
  · exact (go (List.mem_append_left _ (h2 e))).1
  · exact (go (List.mem_append_left _ (h2 e))).2
  · exact (go (List.mem_append_right _ (h3 e))).1
  · exact (go (List.mem_append_right _ (h3 e))).2
private def ix (m : ℕ) (z : ℤ) := (z % (m:ℤ)).toNat
private def shifts (m : ℕ) := (rs.map (ix m)).eraseDups
private def rot (m u r : ℕ) := ((u <<< r) &&& ((1 <<< m)-1)) ||| (u >>> (m-r))
private def bits (m : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => let u := bits m k; ((shifts m).map (rot m u)).foldr (· ||| ·) 0
private theorem foldIncl (l : List ℕ) {u : ℕ} (h : u ∈ l) (i : ℕ) (hi : u.testBit i = true) : (l.foldr (· ||| ·) 0).testBit i = true := by
  induction l with
  | nil => simp at h
  | cons a l ih => rcases List.mem_cons.mp h with rfl|h <;> simp [Nat.testBit_or, *]
private theorem roll {m u : ℕ} (hm : 0 < m) {x t : ℤ} (h : u.testBit (ix m x) = true) : (rot m u (ix m t)).testBit (ix m (x+t)) = true := by
  have hp : 0 < (m:ℤ) := by exact_mod_cast hm
  have bounds (a : ℤ) := And.intro (Int.emod_nonneg a hp.ne') (Int.emod_lt_of_pos a hp)
  have hx := bounds x; have ht := bounds t; have hy := bounds (x+t)
  have he := Int.add_emod x t (m:ℤ)
  have hy' : ix m (x+t) < m := by unfold ix; omega
  simp only [rot,Nat.testBit_or,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hy',Bool.and_true,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hc : x%(m:ℤ)+t%m < m
  · rw [Int.emod_eq_of_lt (by omega) hc] at he
    left; refine ⟨by unfold ix; omega, ?_⟩; convert h using 2 <;> unfold ix <;> omega
  · have he' : (x+t)%(m:ℤ) = x%m+t%m-m := by
      rw [he, ← Int.sub_emod_right]; apply Int.emod_eq_of_lt <;> omega
    right; convert h using 2 <;> unfold ix <;> omega
private theorem bitsOk {m : ℕ} (hm : 0 < m) (hd : (m:ℤ) ∣ M) (k : ℕ) {j : ℕ} (hj : j ≤ k) {z : ℤ} (hz : Reach j z) : (bits m k).testBit (ix m z) = true := by
  induction k generalizing j z with
  | zero =>
    have hj0 : j=0 := by omega
    subst j; change z=0 at hz; subst z; simp [ix,bits]
  | succ k ih =>
    have go {x t : ℤ} (ht : t%M ∈ rs) (hx : (bits m k).testBit (ix m x) = true) : (bits m (k+1)).testBit (ix m (x+t)) = true := by
      apply foldIncl _ _ _ (roll hm hx)
      apply List.mem_map.mpr; refine ⟨ix m t,?_,rfl⟩
      apply List.mem_eraseDups.mpr; exact List.mem_map.mpr ⟨_,ht,by simp [ix, Int.emod_emod_of_dvd _ hd]⟩
    cases j with
    | zero => simpa using go (x:=z) (t:=0) (by simp [rs]) (ih (by omega : 0 ≤ k) hz)
    | succ j => obtain ⟨t,ht,hr⟩ := hz; simpa using go (inRs ht) (ih (by omega : j ≤ k) hr)

private def mods : List ℕ := [32760,24528,21840,55188,177156,65520,199290,58254,75924,49932,8208,106288,132867]
private def okrow (x : ℤ) := rs.all fun y => mods.any (fun m => !(bits m 3).testBit (ix m (27438-x-y)))
private theorem peel {k j : ℕ} {z : ℤ} (hj : j ≤ k+1) (h : Reach j z) : ∃ t : ℤ, t%M ∈ rs ∧ ∃ l ≤ k, Reach l (z-t) := by
  cases j with
  | zero => exact ⟨0,by simp [rs],0,by omega,by simpa using h⟩
  | succ j => obtain ⟨t,ht,hr⟩ := h; exact ⟨t,inRs ht,j,by omega,hr⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem lower5 (j : ℕ) (hj : j < 6) (h : Reach j 27438) : False := by
  obtain ⟨x,hx,l,hl,hr⟩ := peel (k:=4) (by omega) h
  obtain ⟨y,hy,l',hl',hr'⟩ := peel (k:=3) hl hr
  have hrows : rs.all okrow = true := by rfl
  obtain ⟨m,hm,hno⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hrows _ hx) _ hy)
  have hdv : mods.all (fun m => decide (0 < m ∧ M % (m:ℤ) = 0)) = true := by decide_cbv
  obtain ⟨hp,hd⟩ := of_decide_eq_true (List.all_eq_true.mp hdv _ hm)
  have hd' := Int.dvd_of_emod_eq_zero hd
  have he (n : ℤ) : n ≡ n%M [ZMOD (m:ℤ)] := (show n ≡ n%M [ZMOD M] by simp [Int.ModEq]).of_dvd hd'
  have hh := bitsOk hp hd' 3 hl' hr'
  have he' := ((Int.ModEq.refl (n:=(m:ℤ)) (27438:ℤ)).sub (he x)).sub (he y)
  change (!((bits m 3).testBit (ix m (27438-x%M-y%M)))) = true at hno
  unfold ix at hh hno; rw [he'.eq] at hh; simp [hh] at hno
set_option maxRecDepth 30000 in
private theorem lower4 (j : ℕ) (hj : j < 5) (h : Reach j 2581) : False := by
  have hh := bitsOk (m:=531440) (by decide) (by exact ⟨18981,rfl⟩) 4 (by omega : j ≤ 4) h
  have hne : (bits 531440 4).testBit (ix 531440 2581) = false := by rfl
  simp_all

private theorem least {n v : ℕ} (hv : 0 < v) (lo : ∀ j < n, ¬ Reach j v) (hvR : ∃ j ≤ n, Reach j v) (small : ∀ i : ℕ, i < v → ∃ j < n, Reach j i) : a n = v := by
  obtain ⟨j,hj,hr⟩ := hvR
  have hjn : j = n := by by_contra h; exact lo j (by omega) hr
  subst j
  have hmem : v ∈ {m : ℕ | 0 < m ∧ Reach n (m : ℤ) ∧ ∀ j < n, ¬ Reach j (m : ℤ)} := ⟨hv,hr,lo⟩
  apply Nat.le_antisymm (Nat.sInf_le hmem)
  by_contra hh
  change ¬ v ≤ a n at hh
  obtain ⟨q,hq,hrq⟩ := small (a n) (by omega)
  exact (Nat.sInf_mem ⟨_, hmem⟩).2.2 q hq hrq
set_option maxRecDepth 30000 in
 theorem answer : a 5 = 2581 ∧ a 6 = 27438 := by
  constructor
  · apply least (by decide) lower4 (interval (k:=5) (n:=2582) (by rfl) (by decide))
    intro i hi; obtain ⟨j,hj,h⟩ := upper4 hi; exact ⟨j,by omega,h⟩
  · apply least (by decide) lower5 (interval (k:=6) (n:=27439) (by rfl) (by decide))
    intro i hi; obtain ⟨j,hj,h⟩ := upper5 hi; exact ⟨j,by omega,h⟩
end A306

theorem OMA.solution : OMA.R_oeis_a306589_R1.H2 := A306.answer.2
