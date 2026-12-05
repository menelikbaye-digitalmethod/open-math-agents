import OMAStatements.S_oeis_a393028

-- Reduction oeis-a393028.R1 of A393028: Numbers that can be written in more than one way as s1^x1 + ... + st^xt, with 0 < s1 < ... < st and x1 > ... > xt > 1 for some t >
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393028_R1

open OMA.S_oeis_a393028

/-- Finite initial segment, before the square translates start. -/
def H1 : Prop := ∀ n : ℕ, 1543 < n → n < 739602 → InSeq n

/-- Finite table of two prefixes. Their bounded bases permit a final square. -/
def H2 : Prop := ∀ r : ℕ, 737001 ≤ r → r ≤ 30000000 →
  ∃ l₁ l₂ : List (ℕ × ℕ), l₁ ≠ l₂ ∧
    (IsRep r l₁ ∧ ∀ p ∈ l₁, p.1 ≤ 50 ∧ 3 ≤ p.2) ∧
    (IsRep r l₂ ∧ ∀ p ∈ l₂, p.1 ≤ 50 ∧ 3 ≤ p.2)

/-- One ordered representation without base one suffices in the tail. -/
def H3 : Prop := ∀ m : ℕ, 214080822250000 ≤ m →
  ∃ l : List (ℕ × ℕ), IsRep m l ∧ ∀ p ∈ l, 1 < p.1

lemma append_square {r b : ℕ} {l : List (ℕ × ℕ)} (h : IsRep r l)
    (hb : 50 < b) (hp : ∀ p ∈ l, p.1 ≤ 50 ∧ 3 ≤ p.2) :
    IsRep (r+b^2) (l++[(b,2)]) := by
  obtain ⟨hn,hpos,hord,hs,hhead⟩ := h
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro p hmem
    rcases List.mem_append.mp hmem with hm | hm
    · exact hpos p hm
    · simp only [List.mem_singleton] at hm
      subst p
      exact ⟨by omega, le_rfl⟩
  · apply List.pairwise_append.mpr
    refine ⟨hord,by simp,?_⟩
    intro p hm q hq
    simp only [List.mem_singleton] at hq
    subst q
    obtain ⟨h₁,h₂⟩ := hp p hm
    exact ⟨by omega,by omega⟩
  · simp [hs]
  · cases l with
    | nil => contradiction
    | cons p tail =>
      cases tail with
      | nil =>
        intro hh
        have a : p.1=1 := by simpa using hh
        have e := hhead (by simpa using a)
        have g := (hp p (by simp)).2
        simp at e
        omega
      | cons q tail => simpa using hhead

lemma add_one {m : ℕ} {l : List (ℕ × ℕ)} (h : IsRep m l) (hp : ∀ p ∈ l, 1 < p.1) :
    ∃ l' : List (ℕ × ℕ), l'.head?.map Prod.fst = some 1 ∧ IsRep (m+1) l' := by
  obtain ⟨hn,hpos,hord,hs,_⟩ := h
  cases l with
  | nil => contradiction
  | cons p tail =>
    refine ⟨(1,p.2+1)::p::tail,rfl,by simp,?_,?_,?_,by simp⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        have := (hpos p (by simp)).2
        exact ⟨le_rfl,by omega⟩
      · exact hpos q hq
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hord⟩
      intro q hq
      refine ⟨hp q hq,?_⟩
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        omega
      · have := ((List.pairwise_cons.mp hord).1 q hq).2
        omega
    · simpa only [List.map_cons,List.sum_cons,one_pow] using congrArg (1+·) hs |>.trans (Nat.add_comm 1 m)

lemma window {n : ℕ} (lo : 739602 ≤ n) (hi : n ≤ 214080822250000) :
    ∃ b r : ℕ, 50 < b ∧ 737001 ≤ r ∧ r ≤ 30000000 ∧ n=r+b^2 := by
  let z := (n-737001).sqrt
  have hz : z^2 ≤ n-737001 := by simpa only [pow_two,z] using Nat.sqrt_le (n-737001)
  have hu : n-737001 < (z+1)^2 := by simpa only [pow_two,z,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (n-737001)
  have hz' : 51 ≤ z := by
    by_contra! h
    have h' : z+1 ≤ 51 := by omega
    have := Nat.pow_le_pow_left h' 2
    norm_num at this
    omega
  by_cases cut : 14631500 ≤ z
  · have a := Nat.pow_le_pow_left cut 2
    norm_num at a
    exact ⟨14631500,n-14631500^2,by decide,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  · refine ⟨z,n-z^2,by omega,by omega,?_,by omega⟩
    have := (show (z+1)^2=z^2+2*z+1 by ring)
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393028.main := by
  intro hsmall hprefix hlarge n hn
  by_cases low : n < 739602
  · exact hsmall n hn low
  by_cases high : n ≤ 214080822250000
  · obtain ⟨b,r,hb,rl,ru,eq⟩ := window (by omega) high
    obtain ⟨u,v,huv,⟨hu,pu⟩,hv,pv⟩ := hprefix r rl ru
    rw [eq]
    exact ⟨_,_,fun he => huv (List.append_cancel_right he),append_square hu hb pu,append_square hv hb pv⟩
  · obtain ⟨u,hu,pu⟩ := hlarge n (by omega)
    obtain ⟨v,hv,pv⟩ := hlarge (n-1) (by omega)
    obtain ⟨w,hw,pr⟩ := add_one hv pv
    have diff : u ≠ w := by
      intro eq
      subst w
      cases u with
      | nil => simp at hw
      | cons p tail =>
        have := pu p (by simp)
        simp at hw
        omega
    exact ⟨u,w,diff,hu,by simpa only [Nat.sub_add_cancel (show 1≤n by omega)] using pr⟩

end OMA.R_oeis_a393028_R1
