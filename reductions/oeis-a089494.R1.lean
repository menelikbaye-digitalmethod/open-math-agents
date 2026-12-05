import OMAStatements.S_oeis_a089494

/-!
# Where the three A089494 trajectories enter their basins

The candidate and representative reach a common integer at the indices in the
table. Each representative has a palindrome shortly before that join. A smaller
palindrome-free competitor must therefore reach the part of the representative's
trajectory strictly after that palindrome.

The remaining conditions are absence of palindromes after the common point,
and exclusion of smaller seeds from its basin. The latter is a finite test at
each prescribed representative index: a positive seed reaching value z takes
strictly fewer than z steps. The lemma below proves both directions.

Source: OEIS A089494 and A070788, Klaus Brockhaus.
-/

namespace OMA.R_oeis_a089494_R1
open OMA.S_oeis_a089494

private theorem read_zero (l : List ℕ) : Nat.ofDigits 10 l = 0 ↔ ∀ d ∈ l, d = 0 := by
  induction l with
  | nil => simp
  | cons d l ih => simp [Nat.ofDigits_cons, ih]

private theorem index_lt (x i : ℕ) (hx : 0 < x) :
  i < (fun n i : ℕ => (step^[i]) n) x i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    change i+1 < step^[i+1] x
    rw [Function.iterate_succ_apply']
    change i + 1 < (fun n i : ℕ => (step^[i]) n) x i + reverseDecimal ((fun n i : ℕ => (step^[i]) n) x i)
    have h : reverseDecimal ((fun n i : ℕ => (step^[i]) n) x i) ≠ 0 := by
      intro hz
      have all := (read_zero _).mp hz
      have back : Nat.ofDigits 10 (Nat.digits 10 ((fun n i : ℕ => (step^[i]) n) x i)) = 0 :=
        (read_zero _).mpr (fun d hd => all d (List.mem_reverse.mpr hd))
      rw [Nat.ofDigits_digits] at back
      omega
    omega

private theorem split_at (x a : ℕ) :
  (∀ i < a, ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) x i)) →
  (∀ t, ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) ((fun n i : ℕ => (step^[i]) n) x a) t)) → ∀ i, ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) x i) := by
  intro front tail
  intro i
  by_cases h : i < a
  · exact front i h
  · simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ i)]
      using tail (i-a)

private theorem criteria (seed candidate palBeforeJoin seedJoin candidateJoin joint : ℕ) :
  (0 < candidate ∧ palBeforeJoin < seedJoin ∧
  (fun n i : ℕ => (step^[i]) n) seed seedJoin = joint ∧ (fun n i : ℕ => (step^[i]) n) candidate candidateJoin = joint ∧
  (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) seed palBeforeJoin) ∧ ¬ (fun n : ℕ => reverseDecimal n = n) joint ∧
  (∀ i : Fin (seedJoin - (palBeforeJoin + 1)), ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) seed (palBeforeJoin + 1 + i))) ∧
  (∀ i : Fin candidateJoin, ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) candidate i))) →
  (IsLeast (Candidates seed) candidate ↔ (∀ t : ℕ, 0 < t → ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) joint t)) ∧ (∀ t : ℕ, let j := palBeforeJoin + 1 + t
    let z := (fun n i : ℕ => (step^[i]) n) seed j
    ∀ x : Fin candidate, 0 < x.val → ∀ i : Fin z, (fun n i : ℕ => (step^[i]) n) x i = z →
      ∃ k : Fin (i.val + 1), (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) x k))) := by
  intro cert
  obtain ⟨hpos, hcut, hs, hc, hp, hmnp, hf, hn⟩ := cert
  constructor
  · intro hm
    have cand := hm.1.2.1
    have full (t : ℕ) : ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) joint t) := by
      simpa only [← hc, ← Function.iterate_add_apply] using cand (t+candidateJoin)
    have base (j : ℕ) (hj : palBeforeJoin < j) : ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) seed j) := by
      by_cases h : j < seedJoin
      · let i : Fin (seedJoin - (palBeforeJoin+1)) := ⟨j-(palBeforeJoin+1), by omega⟩
        have eq : palBeforeJoin+1+i.val = j := by dsimp [i]; omega
        simpa only [eq] using hf i
      · simpa only [← hs, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (by omega : seedJoin ≤ j)] using full (j-seedJoin)
    refine ⟨fun t _ => full t, ?_⟩
    intro t
    dsimp only
    intro x hx i hi
    by_contra! hnone
    have hxall : ∀ k, ¬ (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) x k) := by
      apply split_at x i
      · intro k hk
        exact hnone ⟨k, by omega⟩
      · intro k
        dsimp only
        rw [hi]
        simpa only [← Function.iterate_add_apply] using
          base (k+(palBeforeJoin+1+t)) (by omega)
    have bound := hm.2 (show x.val ∈ Candidates seed from
      ⟨hx, hxall, ⟨i.val, palBeforeJoin+1+t, hi⟩⟩)
    exact (Nat.not_le_of_lt x.isLt) bound
  · rintro ⟨safe, smaller⟩
    refine ⟨⟨hpos, split_at _ _ (fun i hi => hn ⟨i, hi⟩) ?_,
      candidateJoin, seedJoin, hc.trans hs.symm⟩, ?_⟩
    · intro t
      rw [hc]
      cases t with
      | zero => exact hmnp
      | succ t => exact safe _ (Nat.succ_pos _)
    · intro x hx
      obtain ⟨hxpos, hxall, i, j, hit⟩ := hx
      change (fun n i : ℕ => (step^[i]) n) x i = (fun n i : ℕ => (step^[i]) n) seed j at hit
      by_contra! small
      by_cases h : j ≤ palBeforeJoin
      · apply hxall (palBeforeJoin-j+i)
        change (fun n : ℕ => reverseDecimal n = n) ((fun n i : ℕ => (step^[i]) n) x (palBeforeJoin-j+i))
        rw [show (fun n i : ℕ => (step^[i]) n) x (palBeforeJoin-j+i) = (fun n i : ℕ => (step^[i]) n) ((fun n i : ℕ => (step^[i]) n) x i) (palBeforeJoin-j) by
            exact Function.iterate_add_apply _ _ _ _, hit]
        simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel h] using hp
      · let t := j-(palBeforeJoin+1)
        have eq : palBeforeJoin+1+t = j := by dsimp [t]; omega
        have ilt : i < (fun n i : ℕ => (step^[i]) n) seed (palBeforeJoin+1+t) := by
          rw [eq, ← hit]
          exact index_lt x i hxpos
        obtain ⟨k, hk⟩ := smaller t ⟨x, small⟩ hxpos ⟨i, ilt⟩ (by simpa only [eq] using hit)
        exact hxall k hk

def H1 : Prop :=
  let orbit (n i : ℕ) := (step^[i]) n
  let Pal (n : ℕ) := reverseDecimal n = n
  let check (seed candidate palBeforeJoin seedJoin candidateJoin common : ℕ) : Prop :=
    0 < candidate ∧ palBeforeJoin < seedJoin ∧
      orbit seed seedJoin = common ∧ orbit candidate candidateJoin = common ∧
      Pal (orbit seed palBeforeJoin) ∧ ¬ Pal common ∧
      (∀ i : Fin (seedJoin - (palBeforeJoin + 1)), ¬ Pal (orbit seed (palBeforeJoin + 1 + i))) ∧
      (∀ i : Fin candidateJoin, ¬ Pal (orbit candidate i))
  check 5 100000070637875 35 37 3 3933194995023283 ∧
  check 116 1060004932996 32 34 5 365676908676563 ∧
  check 122 100000089687980 36 40 8 22761468886427612

def H2 : Prop :=
  let orbit (n i : ℕ) := (step^[i]) n
  let Pal (n : ℕ) := reverseDecimal n = n
  let check (common : ℕ) : Prop :=
    ∀ t : ℕ, 0 < t → ¬ Pal (orbit common t)
  check 3933194995023283 ∧
  check 365676908676563 ∧
  check 22761468886427612

def H3 : Prop :=
  let orbit (n i : ℕ) := (step^[i]) n
  let Pal (n : ℕ) := reverseDecimal n = n
  let check (seed candidate palBeforeJoin : ℕ) : Prop :=
    ∀ t : ℕ, let j := palBeforeJoin + 1 + t
        let z := orbit seed j
        ∀ x : Fin candidate, 0 < x.val → ∀ i : Fin z, orbit x i = z →
          ∃ k : Fin (i.val + 1), Pal (orbit x k)
  check 5 100000070637875 35 ∧
  check 116 1060004932996 32 ∧
  check 122 100000089687980 36

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a089494.main := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ ⟨g,h,i⟩
  exact ⟨(criteria 5 100000070637875 35 37 3 3933194995023283 a).2 ⟨d,g⟩,
    (criteria 116 1060004932996 32 34 5 365676908676563 b).2 ⟨e,h⟩,
    (criteria 122 100000089687980 36 40 8 22761468886427612 c).2 ⟨f,i⟩⟩

end OMA.R_oeis_a089494_R1
