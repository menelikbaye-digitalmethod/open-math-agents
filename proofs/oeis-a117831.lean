import OMAStatements.S_oeis_a117831

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# A barrier for digit reversal followed by addition of four

Choose an even decimal power L=10^(2h) above the start, with h≥2, and set
B=10^h. Any first excursion across L begins at L+j for 0≤j≤3. The offsets
0 and 2 have short return paths. For j=1 or 3, split the odd-width word
into two half-blocks and its central digit. Write H for the left half in
ordinary order and u for its reversal. At the beginning of a block the
word is H·10B+j, with H having first digit 1. Each pair of steps adds four
to each half-counter, interchanging the sides between the steps. Up to
s pairs the counters have received totals u+4s and j+4s. Their residues
modulo B are odd, and their quotients count the carries into the center.

At s=5B/4 each counter has completed five revolutions. The right counter's
fifth carry arrives on the last step, so the center reaches ten exactly at
the end. This increments H by one and restores the right half and center.
Repeated blocks take H from 10^(h−1) to 2·10^(h−1). At that point an
explicit four-step path returns below L. Every intermediate point stayed
below 10L, giving a finite bound on the entire orbit and hence a repeat.
-/

namespace ReverseAdd
open OMA.S_oeis_a117831

inductive Walk (bound : ℕ) : ℕ → ℕ → Prop
  | refl {x} (hx : x < bound) : Walk bound x x
  | step {x y} (hx : x < bound) (rest : Walk bound (f x) y) : Walk bound x y


private theorem rev_lt (h x : ℕ) : rev h x < 10^h := by
  induction h generalizing x with
  | zero => simp [rev]
  | succ h ih =>
    simp only [rev,pow_succ]
    have ha := Nat.mod_lt x (by decide : 0<10)
    have hb := ih (x/10)
    nlinarith [Nat.mul_le_mul_right (10^h) (show x%10≤9 by omega)]

private theorem rev_high (h a b : ℕ) (ha : a<10) (hb : b<10^h) :
    rev (h+1) (a*10^h+b) = rev h b*10+a := by
  induction h generalizing b with
  | zero =>
    have hz : b=0 := by simpa using hb
    simp [rev,hz,Nat.mod_eq_of_lt ha]
  | succ h ih =>
    have bd : b/10<10^h := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hb)
    have eqn : a*10^(h+1)+b = 10*(a*10^h)+b := by ring
    have eqm : (10*(a*10^h)+b)%10=b%10 := by omega
    simp only [rev,eqn,eqm,Nat.mul_add_div (by decide : 0<10)]
    change b%10*10^(h+1)+rev (h+1) (a*10^h+b/10)=_
    rw [ih (b/10) bd]
    ring

private theorem rev_inv (h x : ℕ) (hx : x<10^h) : rev h (rev h x)=x := by
  induction h generalizing x with
  | zero => simp [rev] at *; omega
  | succ h ih =>
    change rev (h+1) (x%10*10^h+rev h (x/10))=x
    rw [rev_high h _ _ (Nat.mod_lt _ (by decide)) (rev_lt _ _),ih]
    · omega
    · exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hx)

private theorem rev_append (a b u v : ℕ) (_hu : u<10^a) (hv : v<10^b) :
    rev (a+b) (u*10^b+v)=rev b v*10^a+rev a u := by
  induction b generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    simp [this,rev]
  | succ b ih =>
    have eqn : u*10^(b+1)+v=10*(u*10^b)+v := by ring
    have eqm : (10*(u*10^b)+v)%10=v%10 := by omega
    simp only [Nat.add_succ,rev,eqn,eqm,Nat.mul_add_div (by decide : 0<10)]
    change v%10*10^(a+b)+rev (a+b) (u*10^b+v/10)=_
    rw [ih (v/10) ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hv))]
    rw [pow_add]
    ring

theorem next_lt {x h : ℕ} (hx : x<10^h) : f x < 10^h+4 := by
  by_cases hz : x=0
  · subst x; simp [f,rev]
  apply Nat.add_lt_add_right
  apply lt_of_lt_of_le (rev_lt _ _)
  exact Nat.pow_le_pow_right (by decide) (by
    have := (Nat.log_lt_of_lt_pow (by omega : x≠0) hx)
    omega)


private def word (h u c v : ℕ) := (rev h u * 10 + c)*10^h+v

private theorem word_lt (h u c v : ℕ) (hc : c<10) (hv : v<10^h) :
    word h u c v < 10^(2*h+1) := by
  have h1 := rev_lt h u
  have h2 : rev h u*10+c+1≤10^h*10 := by omega
  have hm := Nat.mul_le_mul_right (10^h) h2
  have he : 10^(2*h+1)=10^h*10*10^h := by rw [show 2*h+1=h+1+h by omega,pow_add,pow_succ]
  rw [he]
  unfold word
  nlinarith

private theorem word_step (h u c v : ℕ) (hh : 0<h) (hu : u<10^h) (hud : u%10≠0)
    (hc : c<10) (hv : v<10^h) : f (word h u c v) = word h v c u+4 := by
  have hlt := word_lt h u c v hc hv
  have hr : 10^h≤rev h u*10 := by
    cases h with
    | zero => omega
    | succ h =>
      simp only [rev,pow_succ]
      have hm := Nat.mul_le_mul_right (10^h) (show 1≤u%10 by omega)
      nlinarith
  have hn : 10^(2*h)≤word h u c v := by
    have hm := Nat.mul_le_mul_right (10^h) hr
    rw [show 2*h=h+h by omega,pow_add]
    unfold word
    nlinarith
  rw [f,Nat.log_eq_of_pow_le_of_lt_pow hn hlt]
  apply congrArg (·+4)
  have hhigh : rev h u * 10 + c < 10^(h+1) := by
    have := rev_lt h u
    rw [pow_succ]; omega
  change rev (2*h+1) ((rev h u*10+c)*10^h+v) = _
  rw [show 2*h+1=h+1+h by omega,rev_append (h+1) h _ _ hhigh hv]
  have hsmall : rev (h+1) (rev h u*10+c) = c*10^h+u := by
    have ha := rev_append h 1 (rev h u) c (rev_lt h u) (by simpa using hc)
    simpa [rev,Nat.mod_eq_of_lt hc,rev_inv h u hu] using ha
  rw [hsmall]
  unfold word
  ring

private theorem walk_trans {B x y z : ℕ} (h : Walk B x y) (g : Walk B y z) : Walk B x z := by
  induction h with
  | refl _ => exact g
  | step hx _ ih => exact Walk.step hx (ih g)

private theorem counter_step (u s B : ℕ) :
    (u+4*s)%B+4 + B*((u+4*s)/B) = (u+4*(s+1))%B+B*((u+4*(s+1))/B) := by
  have h0 := Nat.mod_add_div (u+4*s) B
  have h1 := Nat.mod_add_div (u+4*(s+1)) B
  omega


/-- The left and right halves each run through five complete revolutions.
The tenth carry crosses the central digit exactly at the last half-step. -/
private theorem block (k H j : ℕ) (hH : 10^(k+1)≤H) (hH' : H<2*10^(k+1))
    (hj : j<4) (ho : j%2=1) :
    Walk (10^(2*(k+2)+1)) (H*10*10^(k+2)+j) ((H+1)*10*10^(k+2)+j) := by
  let h := k+2
  let B := 10^h
  let N := 125*10^k
  let u := rev h H
  have hB : B=100*10^k := by dsimp [B,h]; ring
  have hB' : B=10^(k+1)*10 := by dsimp [B,h]; rw [pow_succ]
  have hN : 4*N=5*B := by dsimp [N]; omega
  have bpos : 0<B := by dsimp [B]; positivity
  have blarge : 100≤B := by
    have : 0<10^k := by positivity
    omega
  have pg : 0<10^(k+1) := by positivity
  have hb0 : H+1<B := by omega
  have hu : u<B := rev_lt _ _
  have uj : u%2=1 := by
    have he : H=1*10^(k+1)+(H-10^(k+1)) := by omega
    have hr := rev_high (k+1) 1 (H-10^(k+1)) (by decide) (by omega)
    dsimp [u,h]
    rw [show k+2=k+1+1 by omega,he,hr]
    omega
  have twoB : 2∣B := by use 50*10^k; omega
  let R (z s : ℕ) := (z+4*s)%B
  let Q (z s : ℕ) := (z+4*s)/B
  have rl (z s : ℕ) : R z s<B := Nat.mod_lt _ bpos
  have oddEnd (z s : ℕ) (hz : z%2=1) : R z s%10≠0 := by
    have he := Nat.mod_mod_of_dvd (z+4*s) twoB
    change (z+4*s)%B%10≠0
    omega
  have cu {s : ℕ} (hs : s≤N) : Q u s≤5 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul bpos).2
    omega
  have cj {s : ℕ} (hs : s<N) : Q j s≤4 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul bpos).2
    omega
  let state (s : ℕ) := word h (R u s) (Q u s+Q j s) (R j s)
  let half (s : ℕ) := word h (R j s) (Q u (s+1)+Q j s) (R u (s+1))
  have sBound {s : ℕ} (hs : s<N) : state s<10^(2*h+1) :=
    word_lt _ _ _ _ (by have := cu (Nat.le_of_lt hs); have := cj hs; omega) (rl _ _)
  have hBound {s : ℕ} (hs : s<N) : half s<10^(2*h+1) :=
    word_lt _ _ _ _ (by have := cu (show s+1≤N by omega); have := cj hs; omega) (rl _ _)
  have wstep {s : ℕ} (hs : s<N) : f (state s)=half s := by
    have hc : Q u s+Q j s<10 := by have := cu (Nat.le_of_lt hs); have := cj hs; omega
    rw [show state s=word h (R u s) (Q u s+Q j s) (R j s) by rfl,
      word_step _ _ _ _ (by dsimp [h]; omega) (rl _ _) (oddEnd _ _ uj) hc (rl _ _)]
    have hz : R u s+4+B*Q u s=R u (s+1)+B*Q u (s+1) := counter_step _ _ _
    unfold half word
    change (rev h (R j s)*10+(Q u s+Q j s))*B+R u s+4 =
      (rev h (R j s)*10+(Q u (s+1)+Q j s))*B+R u (s+1)
    nlinarith only [hz]
  have hstep {s : ℕ} (hs : s<N) : f (half s)=state (s+1) := by
    have hc : Q u (s+1)+Q j s<10 := by have := cu (show s+1≤N by omega); have := cj hs; omega
    rw [show half s=word h (R j s) (Q u (s+1)+Q j s) (R u (s+1)) by rfl,
      word_step _ _ _ _ (by dsimp [h]; omega) (rl _ _) (oddEnd _ _ ho) hc (rl _ _)]
    have hz : R j s+4+B*Q j s=R j (s+1)+B*Q j (s+1) := counter_step _ _ _
    unfold state word
    change (rev h (R u (s+1))*10+(Q u (s+1)+Q j s))*B+R j s+4 =
      (rev h (R u (s+1))*10+(Q u (s+1)+Q j (s+1)))*B+R j (s+1)
    nlinarith only [hz]
  have lastR (z : ℕ) (hz : z<B) : R z N=z := by
    dsimp [R]; rw [hN,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hz]
  have lastQ (z : ℕ) (hz : z<B) : Q z N=5 := by
    dsimp [Q]; rw [hN,Nat.add_mul_div_right _ _ bpos,Nat.div_eq_of_lt hz]
  have hjB : j<B := by omega
  have hHsmall : H<10^h := by change H<B; omega
  have inv : rev h u=H := rev_inv _ _ hHsmall
  have last : state N=(H+1)*10*B+j := by
    dsimp only [state]; rw [lastR _ hu,lastR _ hjB,lastQ _ hu,lastQ _ hjB]
    unfold word; rw [inv]; change (H*10+(5+5))*B+j=(H+1)*10*B+j; ring
  have first : state 0=H*10*B+j := by
    simp [state,R,Q,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hjB,Nat.div_eq_of_lt hu,
      Nat.div_eq_of_lt hjB,word,inv,B]
  have lastB : state N < 10^(2*h+1) := by
    rw [last,show 2*h+1=h+1+h by omega,pow_add,pow_succ]
    change (H+1)*10*B+j < B*10*B
    have hm := Nat.mul_le_mul_right B (show (H+1)*10+1≤B*10 by omega)
    nlinarith
  have chain (s : ℕ) (hs : s≤N) : Walk (10^(2*h+1)) (state 0) (state s) := by
    induction s with
    | zero => exact Walk.refl (sBound (by dsimp [N]; positivity))
    | succ s ih =>
      apply walk_trans (ih (by omega))
      apply Walk.step (sBound (by omega))
      rw [wstep (by omega)]
      apply Walk.step (hBound (by omega))
      rw [hstep (by omega)]
      apply Walk.refl
      rcases Nat.lt_or_eq_of_le hs with hp|hp
      · exact sBound hp
      · simpa [hp] using lastB
  simpa only [first,last] using chain N (le_refl _)


private theorem rev_zero (d : ℕ) : rev d 0=0 := by
  induction d with | zero => rfl | succ d ih => simp [rev,ih]

/-- One reversal on a sparse word with two occupied endpoint digits,
including the case in which a trailing digit has just carried to ten. -/
private theorem sparse (d a b : ℕ) (ha : 0<a) (ha' : a<10) (hb : b≤10) :
    f (a*10^(d+2)+b)=
      (if b=10 then 10^(d+1) else b*10^(d+2))+a+4 := by
  have hp : 0<10^d := by positivity
  have hp' : 10^(d+2)=100*10^d := by ring
  have hsmall : b<10^(d+2) := by omega
  have hl : 10^(d+2)≤a*10^(d+2)+b := by
    nlinarith [Nat.mul_le_mul_right (10^(d+2)) (show 1≤a by omega)]
  have hu : a*10^(d+2)+b<10^(d+2+1) := by
    rw [show 10^(d+2+1)=10^(d+2)*10 by rfl]
    have hm := Nat.mul_le_mul_right (10^(d+2)) (show a+1≤10 by omega)
    nlinarith
  rw [f,Nat.log_eq_of_pow_le_of_lt_pow hl hu,show d+2+1=1+(d+2) by omega,
    rev_append 1 (d+2) a b (by simpa using ha') hsmall]
  have ar : rev 1 a=a := by simp [rev,Nat.mod_eq_of_lt ha']
  rw [ar]
  by_cases he : b=10
  · subst b
    simp [rev,rev_zero]; ring
  · have bh : b<10 := by omega
    simp [he,rev,Nat.mod_eq_of_lt bh,Nat.div_eq_of_lt bh,rev_zero]; ring

private theorem traps (d a j : ℕ) (haj : (a=1 ∧ (j=0 ∨ j=2)) ∨ (a=2 ∧ (j=1 ∨ j=3))) :
    ∃ y, y<10^(d+2) ∧ Walk (10^(d+2+1)) (a*10^(d+2)+j) y := by
  let P := 10^(d+2)
  have hP : 100≤P := by
    dsimp [P]
    have : 0<10^d := by positivity
    rw [show 10^(d+2)=100*10^d by ring]
    omega
  have hU : 10^(d+2+1)=10*P := by dsimp [P]; ring
  have hD : 10^(d+1)*10=P := by rfl
  have go (a b : ℕ) (ha : 0<a) (ha' : a<10) (hb : b<10) :
      f (a*P+b)=b*P+(a+4) := by
    have := sparse d a b ha ha' (by omega)
    simpa [if_neg (by omega : b≠10),Nat.add_assoc,P] using this
  have stop (a : ℕ) (ha : 0<a) (ha' : a<10) : f (a*P+10)=10^(d+1)+a+4 := by
    simpa [P] using sparse d a 10 ha ha' (by decide)
  rw [hU]
  change ∃ y, y<P ∧ Walk (10*P) (a*P+j) y
  rcases haj with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · refine ⟨5,by omega,Walk.step (by omega) ?_⟩
    rw [go 1 0 (by decide) (by decide) (by decide)]
    simpa using (Walk.refl (show 5<10*P by omega))
  · refine ⟨10^(d+1)+9+4,by omega,?_⟩
    apply Walk.step (by omega)
    rw [go 1 2 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 2 5 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 5 6 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 6 9 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [stop 9 (by decide) (by decide)]
    exact Walk.refl (by omega)
  · refine ⟨10^(d+1)+5+4,by omega,?_⟩
    apply Walk.step (by omega)
    rw [go 2 1 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 1 6 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 6 5 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [stop 5 (by decide) (by decide)]
    exact Walk.refl (by omega)
  · refine ⟨10^(d+1)+7+4,by omega,?_⟩
    apply Walk.step (by omega)
    rw [go 2 3 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 3 6 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [go 6 7 (by decide) (by decide) (by decide)]
    apply Walk.step (by omega)
    rw [stop 7 (by decide) (by decide)]
    exact Walk.refl (by omega)


/-- An excursion into odd decimal width first enters at one of four
integers. Every one of these excursions returns across the lower barrier
while staying below the next power of ten. -/
theorem barrier (k j : ℕ) (hj : j<4) :
    ∃ y, y < 10^(2*(k+2)) ∧ Walk (10^(2*(k+2)+1)) (10^(2*(k+2))+j) y := by
  let T := 10^(k+1)
  let B := 10^(k+2)
  let L := 10^(2*(k+2))
  let U := 10^(2*(k+2)+1)
  have hp : 0<T := by dsimp [T]; positivity
  have he : T*10*B=L := by dsimp [T,B,L]; ring
  have bound : L+j<U := by
    have hL : 0<L := by dsimp [L]; positivity
    have hUL : U=L*10 := by rfl
    omega
  have hindex : 2*(k+2)=(2*k+2)+2 := by omega
  by_cases ev : j=0 ∨ j=2
  · have hh := traps (2*k+2) 1 j (Or.inl ⟨rfl,ev⟩)
    simpa only [←hindex,one_mul] using hh
  · have oddj : j=1 ∨ j=3 := by omega
    have hodd : j%2=1 := by omega
    have chain (t : ℕ) (ht : t≤T) : Walk U (L+j) ((T+t)*10*B+j) := by
      induction t with
      | zero => simpa only [Nat.add_zero,he] using Walk.refl bound
      | succ t ih =>
        have step := block k (T+t) j (by change T≤T+t; omega)
          (by change T+t<2*T; omega) hj hodd
        exact walk_trans (ih (by omega)) (by simpa only [Nat.add_assoc] using step)
    have hi : (T+T)*10*B=2*L := by rw [←he]; ring
    have path := chain T (le_refl _)
    rw [hi] at path
    obtain ⟨y,hy,tail⟩ := traps (2*k+2) 2 j (Or.inr ⟨rfl,oddj⟩)
    rw [←hindex] at hy tail
    exact ⟨y,hy,walk_trans path tail⟩

private theorem walk_start {x y u : ℕ} (w : Walk u x y) : x < u := by
  cases w with
  | refl h => exact h
  | step h _ => exact h

theorem finish (next_lt : ∀ {x h : ℕ}, x<10^h → f x < 10^h+4)
    (barrier : ∀ k j : ℕ, j<4 → ∃ y, y < 10^(2*(k+2)) ∧
      Walk (10^(2*(k+2)+1)) (10^(2*(k+2))+j) y) :
    ∀ n : ℕ, 0 < n → ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
  intro n _
  let L := 10^(2*(n+2))
  let U := 10^(2*(n+2)+1)
  have lu : L<U := Nat.pow_lt_pow_right (by decide : 1<10) (Nat.lt_succ_self _)
  have small : n<L := by
    dsimp [L]
    have h : 2*(n+2) < 2^(2*(n+2)) := Nat.lt_two_pow_self
    have h' : 2^(2*(n+2)) ≤ 10^(2*(n+2)) := Nat.pow_le_pow_left (by decide) _
    omega
  let good (x : ℕ) := ∃ y, y<L ∧ Walk U x y
  have below {x : ℕ} (hx : x<L) : good x := ⟨x,hx,.refl (hx.trans lu)⟩
  have step {x : ℕ} (hx : good x) : good (f x) := by
    by_cases xl : x<L
    · by_cases sl : f x<L
      · exact below sl
      · have top : f x<L+4 := next_lt xl
        let j := f x-L
        have hj : j<4 := by dsimp [j]; omega
        have eq : f x=L+j := by dsimp [j]; omega
        rw [eq]
        exact barrier n j hj
    · obtain ⟨y,hy,w⟩ := hx
      cases w with
      | refl _ => exact (xl hy).elim
      | step _ tail => exact ⟨y,hy,tail⟩
  have valid (t : ℕ) : good (f^[t] n) := by
    induction t with
    | zero => exact below small
    | succ t ih => simpa only [Function.iterate_succ_apply'] using step ih
  let g (t : Fin (U+1)) : Fin U :=
    ⟨f^[t.val] n, by obtain ⟨_,_,w⟩ := valid t.val; exact walk_start w⟩
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have ne : i.val ≠ j.val := fun e => hn (Fin.ext e)
  have eq : f^[i.val] n = f^[j.val] n := congrArg Fin.val he
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,j,h,eq⟩
  · exact ⟨j,i,h,eq.symm⟩

end ReverseAdd

theorem OMA.solution : type_of% @OMA.S_oeis_a117831.main :=
  ReverseAdd.finish @ReverseAdd.next_lt ReverseAdd.barrier
