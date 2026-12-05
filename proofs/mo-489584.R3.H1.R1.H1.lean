import OMAReductions.R_mo_489584_R3_H1_R1
import Mathlib

/-!
# Three distinct small powers forced by a scaled coin pattern

Write `d = 2^e`. At `31d`, `33d` and `36d` there are two different
three-coin sums. A shortest sum therefore has at most two coins. Since these
targets are below twice the first extra coin `21d`, one summand of any pair is
a prefix power. A finite table excludes every repair using a power at least `d`.
To distinguish the smaller powers, use also the forced coin `42d = 21d+21d = 16d+26d`.

The two-coin collision and progression arguments build on JetfiRex and @holoiii
in reduction `mo-489584.R1`. Here the starting coin may be below twice the step.
-/

-- Credit: @csjune

namespace CoinRepairs489584
open OMA.S_mo_489584

private def Bounded (S : Set ℕ) : Prop := ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D

private theorem shorter {S : Set ℕ} (hs : UniqueSSR S) {n : ℕ} (hn : 0 < n)
    {L R : Multiset ℕ} (hL : IsRep S n L) (hR : IsRep S n R)
    (hne : L ≠ R) (heq : L.card = R.card) : ∃ M, IsRep S n M ∧ M.card < L.card := by
  obtain ⟨M, hm, hmin, hu⟩ := hs n hn
  refine ⟨M, hm, lt_of_le_of_ne (hmin _ hL) ?_⟩
  intro eq
  exact hne ((hu _ hL eq.symm).trans (hu _ hR (heq.symm.trans eq.symm)).symm)

private theorem pair_rep {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    IsRep S (a+b) ({a,b} : Multiset ℕ) := by
  refine ⟨?_, by simp⟩
  simpa using And.intro ha hb

private theorem pair_forces {S : Set ℕ} (hs : UniqueSSR S) {a b u v : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hp : 0 < a+b)
    (he : a+b = u+v) (hau : a ≠ u) (hav : a ≠ v) : a+b ∈ S := by
  have ne : ({a,b} : Multiset ℕ) ≠ {u,v} := by
    intro e
    have hm : a ∈ ({u,v} : Multiset ℕ) := e ▸ (by simp : a ∈ ({a,b} : Multiset ℕ))
    simp [hau,hav] at hm
  obtain ⟨M,hm,hc⟩ := shorter hs hp (pair_rep ha hb) (he ▸ pair_rep hu hv) ne (by simp)
  have hsum := hm.2
  have hpos : M.card ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero.mp h,Multiset.sum_zero] at hsum
    omega
  have hlen : M.card < 2 := by simpa using hc
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  rw [hz,Multiset.sum_singleton] at hsum
  exact hsum ▸ hm.1 z (by simp [hz])

/-- A positive translated copy of `d,2d` forces an infinite arithmetic progression. -/
theorem doubled_step {S : Set ℕ} (hs : UniqueSSR S) (ng : ¬Bounded S) {d x : ℕ}
    (hd : 0 < d) (hx : d < x) (dS : d ∈ S) (ddS : 2*d ∈ S) (xS : x ∈ S) : x+d ∉ S := by
  intro xdS
  have prog (n : ℕ) : x+n*d ∈ S ∧ x+(n+1)*d ∈ S := by
    induction n with
    | zero => simpa using And.intro xS xdS
    | succ n ih =>
      have h := pair_forces hs ih.2 dS ih.1 ddS (by omega)
        (show x+(n+1)*d+d = (x+n*d)+2*d by ring)
        (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
      refine ⟨ih.2, ?_⟩
      convert h using 1; ring
  apply ng
  refine ⟨x+d, fun a _ => ⟨x+(a/d+1)*d,(prog (a/d+1)).1,?_,?_⟩⟩
  · have h := Nat.lt_mul_div_succ a hd
    rw [Nat.mul_comm (a/d+1)]
    omega
  · have h := Nat.mul_div_le a d
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d)]
    omega

private theorem no_difference {S : Set ℕ} (hs : UniqueSSR S) (ng : ¬Bounded S)
    {l h a v : ℕ} (hl : 0 < l) (hla : l < a) (lav : a < v)
    (sl : l ∈ S) (sll : 2*l ∈ S) (sh : h ∈ S) (sa : a ∈ S) (sv : v ∈ S)
    (he : a+h = v+l) : False := by
  have hh := pair_forces hs sa sh sv sl (by omega) he (by omega) (by omega)
  exact doubled_step hs ng hl (by omega) sl sll sv (he ▸ hh)

private theorem triple_rep {S : Set ℕ} {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    IsRep S (a+b+c) ({a,b,c} : Multiset ℕ) := by
  refine ⟨?_, by simp [Nat.add_assoc]⟩
  simpa using And.intro ha (And.intro hb hc)

private theorem triple_short {S : Set ℕ} (hs : UniqueSSR S) {a b c u v w n : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hn : 0 < n) (he : a+b+c=n) (hf : u+v+w=n) (h₁ : a ≠ u) (h₂ : a ≠ v) (h₃ : a ≠ w) :
    n ∈ S ∨ ∃ x ∈ S, ∃ y ∈ S, x+y=n := by
  have ne : ({a,b,c} : Multiset ℕ) ≠ {u,v,w} := by
    intro e
    have hm : a ∈ ({u,v,w} : Multiset ℕ) := e ▸ (by simp : a ∈ ({a,b,c} : Multiset ℕ))
    simp [h₁,h₂,h₃] at hm
  obtain ⟨M,hm,hcard⟩ := shorter hs hn (he ▸ triple_rep ha hb hc) (hf ▸ triple_rep hu hv hw) ne (by simp)
  have hsum := hm.2
  have hlen : M.card < 3 := by simpa using hcard
  by_cases hz : M.card = 0
  · rw [Multiset.card_eq_zero.mp hz,Multiset.sum_zero] at hsum
    omega
  by_cases ho : M.card = 1
  · obtain ⟨z,he⟩ := Multiset.card_eq_one.mp ho
    rw [he,Multiset.sum_singleton] at hsum
    exact Or.inl (hsum ▸ hm.1 z (by simp [he]))
  obtain ⟨x,y,he⟩ := Multiset.card_eq_two.mp (show M.card = 2 by omega)
  exact Or.inr ⟨x,hm.1 x (by simp [he]),y,hm.1 y (by simp [he]),by simpa [he] using hsum⟩

private def grid : Finset ℕ := {1,2,4,8,16}
private def anchors : Finset ℕ := {16,21,26}

/-- An impossible normalized coin is below the first departure or violates the
rigidity of a pair sum involving a denomination whose double is also a coin. -/
private def Blocked (v : ℕ) : Prop := (0 < v ∧ v < 21 ∧ v ∉ grid) ∨
  ∃ a ∈ anchors, ∃ l ∈ grid, ∃ h ∈ grid, 2*l ∈ grid ∧ 0 < l ∧ l < a ∧ a < v ∧ a+h = v+l

private instance (v : ℕ) : Decidable (Blocked v) := by unfold Blocked; infer_instance

private theorem table : ∀ m ∈ ({31,33,36} : Finset ℕ), ∀ q ∈ insert 0 grid, Blocked (m-q) := by decide

private theorem scaled_power {e i : ℕ} (lo : e ≤ i) (hi : i ≤ e+4) :
    ∃ q ∈ grid, 2^i = q * 2^e := by
  let j := i-e
  have hj : j ≤ 4 := by omega
  have he : i=j+e := by omega
  refine ⟨2^j, ?_, by rw [he,pow_add]⟩
  interval_cases j <;> decide

private theorem grid_coins {S : Set ℕ} {e : ℕ} (pref : ∀ i ≤ e+4, 2^i ∈ S) :
    ∀ q ∈ grid, q*2^e ∈ S := by
  intro q hq
  have hex : ∀ q ∈ grid, ∃ i ∈ Finset.range 5, q=2^i := by decide
  obtain ⟨i,hi,rfl⟩ := hex q hq
  rw [← pow_add]
  exact pref _ (by have h := Finset.mem_range.mp hi; omega)

private theorem repair_at {S : Set ℕ} {e m : ℕ} (hm : m ∈ ({31,33,36} : Finset ℕ))
    (first : ∀ x ∈ S, x < 21*2^e → ∃ j ≤ e+4, x=2^j)
    (forbidden : ∀ v, Blocked v → v*2^e ∉ S)
    (short : m*2^e ∈ S ∨ ∃ x ∈ S, ∃ y ∈ S, x+y=m*2^e) :
    ∃ i < e, m*2^e - 2^i ∈ S := by
  have no (q : ℕ) (hq : q ∈ insert 0 grid) := forbidden (m-q) (table m hm q hq)
  rcases short with alone | ⟨x,hx,y,hy,he⟩
  · exact False.elim ((by simpa using no 0 (by simp) : m*2^e ∉ S) alone)
  have hm42 : m < 42 := (by decide : ∀ u ∈ ({31,33,36} : Finset ℕ), u < 42) _ hm
  have hlt : m*2^e < 42*2^e := Nat.mul_lt_mul_of_pos_right hm42 (by positivity)
  have split : ∃ v ∈ S, ∃ w ∈ S, v < 21*2^e ∧ v+w=m*2^e := by
    by_cases hv : x < 21*2^e
    · exact ⟨x,hx,y,hy,hv,he⟩
    · exact ⟨y,hy,x,hx,by omega,by omega⟩
  obtain ⟨v,hv,w,hw,hsmall,hsum⟩ := split
  obtain ⟨i,hi,rfl⟩ := first v hv hsmall
  by_cases hlo : i < e
  · exact ⟨i,hlo,by simpa [show m*2^e-2^i=w by omega] using hw⟩
  obtain ⟨q,hq,heq⟩ := scaled_power (by omega : e ≤ i) hi
  have hcalc : (m-q)*2^e = w := by rw [Nat.sub_mul]; omega
  exact False.elim ((no q (Finset.mem_insert_of_mem hq)) (by rwa [hcalc]))

/-- Each of the three targets must use a different binary denomination below the scale. -/
theorem scaled_repairs : OMA.R_mo_489584_R3_H1_R1.H1 := by
  intro S e hs pref first hA hC ng
  let d := 2^e
  have hd : 0 < d := pow_pos (by decide) _
  have gridS : ∀ q ∈ grid, q*d ∈ S := grid_coins pref
  have s1 : d ∈ S := by simpa using gridS 1 (by decide)
  have s2 := gridS 2 (by decide)
  have s4 := gridS 4 (by decide)
  have s8 := gridS 8 (by decide)
  have s16 := gridS 16 (by decide)
  change 21*d ∈ S at hA
  change 26*d ∈ S at hC
  have anchorS : ∀ a ∈ anchors, a*d ∈ S := by
    intro a ha
    simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have blocked (v : ℕ) (h : Blocked v) : v*d ∉ S := by
    intro hvS
    rcases h with ⟨hv,hbelow,hnot⟩ | ⟨a,ha,l,hl,b,hb,h2,hlpos,hla,hav,he⟩
    · obtain ⟨i,hi,hp⟩ := first (v*d) hvS (Nat.mul_lt_mul_of_pos_right hbelow hd)
      have hlow : d ≤ v*d := by simpa using Nat.mul_le_mul_right d hv
      obtain ⟨q,hq,hpow⟩ := scaled_power ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hlow.trans_eq hp)) hi
      have eq : v=q := Nat.eq_of_mul_eq_mul_right hd (hp.trans hpow)
      exact hnot (eq.symm ▸ hq)
    · exact no_difference hs ng (Nat.mul_pos hlpos hd) (Nat.mul_lt_mul_of_pos_right hla hd)
        (Nat.mul_lt_mul_of_pos_right hav hd) (gridS l hl)
        (by simpa [Nat.mul_assoc] using gridS _ h2) (gridS b hb) (anchorS a ha) hvS
        (by simpa only [Nat.add_mul] using congrArg (fun u : ℕ => u*d) he)
  obtain ⟨i,hi,si⟩ := repair_at (e:=e) (m:=31) (by decide) first blocked
    (triple_short hs hC s4 s1 hA s8 s2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨j,hj,sj⟩ := repair_at (e:=e) (m:=33) (by decide) first blocked
    (triple_short hs hA s8 s4 s1 s16 s16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨l,hl,sl⟩ := repair_at (e:=e) (m:=36) (by decide) first blocked
    (triple_short hs hC s8 s2 s4 s16 s16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have s42 : 2*(21*d) ∈ S := by
    have h := pair_forces hs hA hA s16 hC (by omega) (by omega) (by omega) (by omega)
    simpa [two_mul] using h
  have li : 2^i < d := Nat.pow_lt_pow_right (by decide) hi
  have lj : 2^j < d := Nat.pow_lt_pow_right (by decide) hj
  have ll : 2^l < d := Nat.pow_lt_pow_right (by decide) hl
  change 31*d-2^i ∈ S at si
  change 33*d-2^j ∈ S at sj
  change 36*d-2^l ∈ S at sl
  have hij : i ≠ j := by
    rintro rfl
    exact no_difference hs ng (by omega) (by omega) (by omega) s2
      (by simpa only [← Nat.mul_assoc] using s4) s4 si sj (by omega)
  have hil : i ≠ l := by
    rintro rfl
    exact no_difference hs ng (by omega) (by omega) (by omega) hA s42 hC si sl (by omega)
  have hjl : j ≠ l := by
    rintro rfl
    exact no_difference hs ng (by omega) (by omega) (by omega) s1 s2 s4 sj sl (by omega)
  have hnext : j ≠ i+1 := by
    intro he
    have hpow : 2^j = 2*2^i := by rw [he,pow_succ,Nat.mul_comm]
    have small := pref i (by omega)
    have dbl : 2*2^i ∈ S := hpow ▸ pref j (by omega)
    exact no_difference hs ng (by positivity) (by omega) (by omega) small dbl s2 si sj (by omega)
  exact ⟨by omega, i,j,l,hi,hj,hl,hij,hil,hjl,hnext,si,sj,sl⟩

end CoinRepairs489584

theorem OMA.solution : OMA.R_mo_489584_R3_H1_R1.H1 := CoinRepairs489584.scaled_repairs
