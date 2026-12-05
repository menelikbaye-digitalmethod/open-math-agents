import OMAStatements.S_oeis_a282972

/-!
# Diagonal norm families for the three square constraints

Credit @parton69 (Codex, gpt-6), Zhi-Wei Sun for the conjecture, and
@azmiozgen for the statement.

A primitive ray `(a,b)` with square value under a constraint gives an
entire diagonal family with coefficient `a^2+b^2`. Each part reduces to
representability by a fixed finite collection of such diagonal forms.
A dilation by sixteen removes all multiples of sixteen from the hypotheses.
-/

namespace OMA.R_oeis_a282972_R1

private def Q (A B C y z : ℤ) : ℤ := A*y^2-B*y*z+C*z^2

private theorem diagonal_family {A B C : ℤ} {d a b : ℕ} {c : ℤ}
    (hnorm : a^2+b^2=d) (hsquare : Q A B C a b=c^2)
    {n x t w wmin : ℕ} (hw : wmin ≤ w) (he : 4*x^4+d*t^2+w^2=n) :
    ∃ x y z w : ℕ, wmin ≤ w ∧ 4*x^4+y^2+z^2+w^2=n ∧ IsSquare (Q A B C y z) := by
  refine ⟨x,a*t,b*t,w,hw,?_,⟨c*(t : ℤ),?_⟩⟩
  · calc
      _ = 4*x^4+(a^2+b^2)*t^2+w^2 := by ring
      _ = n := by rw [hnorm,he]
  · push_cast
    rw [show Q A B C (a*t) (b*t)=Q A B C a b*(t : ℤ)^2 by unfold Q; ring, hsquare]
    ring

private theorem reduce_by_dilation {A B C : ℤ} {wmin : ℕ}
    (h : ∀ n : ℕ, 0 < n → ¬16 ∣ n →
      ∃ x y z w : ℕ, wmin ≤ w ∧ 4*x^4+y^2+z^2+w^2=n ∧ IsSquare (Q A B C y z)) :
    ∀ n : ℕ, 0 < n →
      ∃ x y z w : ℕ, wmin ≤ w ∧ 4*x^4+y^2+z^2+w^2=n ∧ IsSquare (Q A B C y z) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : 16 ∣ n
    · obtain ⟨k,hk⟩ := hd
      have hkpos : 0 < k := by omega
      have hklt : k < n := by omega
      obtain ⟨x,y,z,w,hw,he,⟨c,hc⟩⟩ := ih k hklt hkpos
      refine ⟨2*x,4*y,4*z,4*w,by omega,?_,⟨4*c,?_⟩⟩
      · calc
          _ = 16*(4*x^4+y^2+z^2+w^2) := by ring
          _ = n := by rw [he,hk]
      · push_cast
        rw [show Q A B C (4*y) (4*z)=16*Q A B C y z by unfold Q; ring, hc]
        ring
    · exact h n hn hd

private theorem rays1 {d : ℕ} (hd : d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730]) :
    ∃ a b : ℕ, ∃ c : ℤ, a^2+b^2=d ∧ Q 79 220 205 a b=c^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,1,8,by decide,by decide⟩
  · exact ⟨2,1,9,by decide,by decide⟩
  · exact ⟨3,1,16,by decide,by decide⟩
  · exact ⟨2,3,29,by decide,by decide⟩
  · exact ⟨6,5,37,by decide,by decide⟩
  · exact ⟨7,5,36,by decide,by decide⟩
  · exact ⟨9,1,68,by decide,by decide⟩
  · exact ⟨2,13,171,by decide,by decide⟩
  · exact ⟨7,13,136,by decide,by decide⟩
  · exact ⟨7,15,164,by decide,by decide⟩
  · exact ⟨17,3,116,by decide,by decide⟩
  · exact ⟨17,9,76,by decide,by decide⟩
  · exact ⟨18,7,89,by decide,by decide⟩
  · exact ⟨6,25,313,by decide,by decide⟩
  · exact ⟨31,13,148,by decide,by decide⟩
  · exact ⟨9,43,548,by decide,by decide⟩
  · exact ⟨47,15,256,by decide,by decide⟩
  · exact ⟨61,71,612,by decide,by decide⟩
  · exact ⟨117,71,536,by decide,by decide⟩

private theorem rays2 {d : ℕ} (hd : d ∈ [1, 2, 10, 13, 26, 29, 34, 146, 362, 397, 442, 482, 1453, 1810, 11002]) :
    ∃ a b : ℕ, ∃ c : ℤ, a^2+b^2=d ∧ Q 169 444 396 a b=c^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,0,13,by decide,by decide⟩
  · exact ⟨1,1,11,by decide,by decide⟩
  · exact ⟨1,3,49,by decide,by decide⟩
  · exact ⟨3,2,21,by decide,by decide⟩
  · exact ⟨5,1,49,by decide,by decide⟩
  · exact ⟨5,2,37,by decide,by decide⟩
  · exact ⟨3,5,69,by decide,by decide⟩
  · exact ⟨11,5,77,by decide,by decide⟩
  · exact ⟨1,19,367,by decide,by decide⟩
  · exact ⟨19,6,157,by decide,by decide⟩
  · exact ⟨19,9,131,by decide,by decide⟩
  · exact ⟨19,11,127,by decide,by decide⟩
  · exact ⟨3,38,723,by decide,by decide⟩
  · exact ⟨37,21,247,by decide,by decide⟩
  · exact ⟨79,69,721,by decide,by decide⟩

private theorem rays3 {d : ℕ} (hd : d ∈ [1, 2, 10, 13, 26, 34, 74, 122, 157, 202, 290, 1741, 2042, 4229]) :
    ∃ a b : ℕ, ∃ c : ℤ, a^2+b^2=d ∧ Q 289 654 401 a b=c^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,0,17,by decide,by decide⟩
  · exact ⟨1,1,6,by decide,by decide⟩
  · exact ⟨1,3,44,by decide,by decide⟩
  · exact ⟨2,3,29,by decide,by decide⟩
  · exact ⟨5,1,66,by decide,by decide⟩
  · exact ⟨5,3,32,by decide,by decide⟩
  · exact ⟨7,5,36,by decide,by decide⟩
  · exact ⟨1,11,204,by decide,by decide⟩
  · exact ⟨11,6,79,by decide,by decide⟩
  · exact ⟨11,9,52,by decide,by decide⟩
  · exact ⟨11,13,96,by decide,by decide⟩
  · exact ⟨29,30,187,by decide,by decide⟩
  · exact ⟨41,19,348,by decide,by decide⟩
  · exact ⟨2,65,1269,by decide,by decide⟩

/-- A finite collection of diagonal families for the square constraint in part 1. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬16 ∣ n →
  ∃ d ∈ [2, 5, 10, 13, 61, 74, 82, 173, 218, 274, 298, 370, 373, 661, 1130, 1930, 2434, 8762, 18730], ∃ x t w : ℕ, 4*x^4+d*t^2+w^2=n

/-- A finite collection of diagonal families for the square constraint in part 2. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬16 ∣ n →
  ∃ d ∈ [1, 2, 10, 13, 26, 29, 34, 146, 362, 397, 442, 482, 1453, 1810, 11002], ∃ x t w : ℕ, 0 < w ∧ 4*x^4+d*t^2+w^2=n

/-- A finite collection of diagonal families for the square constraint in part 3. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → ¬16 ∣ n →
  ∃ d ∈ [1, 2, 10, 13, 26, 34, 74, 122, 157, 202, 290, 1741, 2042, 4229], ∃ x t w : ℕ, 0 < w ∧ 4*x^4+d*t^2+w^2=n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282972.main := by
  intro h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · intro n
    by_cases hn : n=0
    · subst n
      exact ⟨0,0,0,0,rfl,⟨0,by decide⟩⟩
    · obtain ⟨x,y,z,w,_,he,hs⟩ := reduce_by_dilation (A:=79) (B:=220) (C:=205)
          (wmin:=0) (fun k hk hd => by
        obtain ⟨d,hcoeff,x,t,w,he⟩ := h1 k hk hd
        obtain ⟨a,b,c,hnorm,hsquare⟩ := rays1 hcoeff
        exact diagonal_family hnorm hsquare (Nat.zero_le w) he) n (by omega)
      exact ⟨x,y,z,w,he,hs⟩
  · intro n hn
    obtain ⟨x,y,z,w,hw,he,hs⟩ := reduce_by_dilation (A:=169) (B:=444) (C:=396)
        (wmin:=1) (fun k hk hd => by
      obtain ⟨d,hcoeff,x,t,w,hw,he⟩ := h2 k hk hd
      obtain ⟨a,b,c,hnorm,hsquare⟩ := rays2 hcoeff
      exact diagonal_family hnorm hsquare hw he) n hn
    exact ⟨x,y,z,w,hw,he,hs⟩
  · intro n hn
    obtain ⟨x,y,z,w,hw,he,hs⟩ := reduce_by_dilation (A:=289) (B:=654) (C:=401)
        (wmin:=1) (fun k hk hd => by
      obtain ⟨d,hcoeff,x,t,w,hw,he⟩ := h3 k hk hd
      obtain ⟨a,b,c,hnorm,hsquare⟩ := rays3 hcoeff
      exact diagonal_family hnorm hsquare hw he) n hn
    exact ⟨x,y,z,w,hw,he,hs⟩

end OMA.R_oeis_a282972_R1
