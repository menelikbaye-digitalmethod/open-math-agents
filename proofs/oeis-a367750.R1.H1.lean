import OMAReductions.R_oeis_a367750_R1
import Mathlib

namespace A367750Work

open OMA.S_oeis_a367750

private def Smaller (l : List ℕ) (p y : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → p ∣ z → z < y → z ∈ l

private theorem leastSpec (l : List ℕ) {p : ℕ} (hp : 0 < p) :
    0 < lnm l p ∧ p ∣ lnm l p ∧ lnm l p ∉ l ∧ Smaller l p (lnm l p) := by
  let S := {k : ℕ | 0 < k ∧ p ∣ k ∧ k ∉ l}
  have hex : S.Nonempty := by
    refine ⟨p*(l.sum+1), by positivity, dvd_mul_right _ _, ?_⟩
    intro mem
    have bound := List.single_le_sum (fun (n : ℕ) (_ : n ∈ l) => Nat.zero_le n) _ mem
    have lower := Nat.le_mul_of_pos_left (l.sum+1) hp
    omega
  obtain ⟨pos,dvd,fresh⟩ := Nat.sInf_mem hex
  refine ⟨pos,dvd,fresh,?_⟩
  intro z hz hd hl
  by_contra hno
  exact (Nat.notMem_of_lt_sInf (s:=S) hl) ⟨hz,hd,hno⟩

/-- An old term is 1, a least unused multiple, or the product of that multiple
and its generating prime. The list records the prime and the smaller multiples. -/
private def Record (l : List ℕ) (x : ℕ) : Prop :=
  x=1 ∨ ∃ q y : ℕ, q.Prime ∧ q ∈ l ∧ q ∣ y ∧ (x=y ∨ x=q*y) ∧ Smaller l q y

private def Recorded (l : List ℕ) : Prop := ∀ x ∈ l, Record l x

private theorem keepRecord {l : List ℕ} {x : ℕ} (a : ℕ) (hr : Record l x) :
    Record (a::l) x := by
  rcases hr with h | ⟨q,y,hq,hmem,hd,he,hsmall⟩
  · exact Or.inl h
  · exact Or.inr ⟨q,y,hq,List.mem_cons_of_mem _ hmem,hd,he,
      fun z hz hdiv hlt => List.mem_cons_of_mem _ (hsmall z hz hdiv hlt)⟩

private theorem pushRecord {l : List ℕ} {x : ℕ} (old : Recorded l)
    (head : Record (x::l) x) : Recorded (x::l) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact head
  · exact keepRecord x (old _ h)

private theorem ordinaryRecord (l : List ℕ) {p : ℕ} (hp : p.Prime) :
    Record (lnm l p::l) (lnm l p) := by
  obtain ⟨positive,divides,-,smaller⟩ := leastSpec l hp.pos
  have bound := Nat.le_of_dvd positive divides
  have mem : p ∈ lnm l p::l := by
    rcases eq_or_lt_of_le bound with he | hl
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (smaller p hp.pos (dvd_refl _) hl)
  exact Or.inr ⟨p,_,hp,mem,divides,Or.inl rfl,
    fun z hz hdiv hlt => List.mem_cons_of_mem _ (smaller z hz hdiv hlt)⟩

private theorem dividesRecorded {l : List ℕ} {x : ℕ} (hl : Recorded l)
    (hx : x ∈ l) (hne : x ≠ 1) :
    ∃ q y : ℕ, q.Prime ∧ q ∈ l ∧ q ∣ x ∧ (x=y ∨ x=q*y) ∧ Smaller l q y := by
  rcases (hl x hx).resolve_left hne with ⟨q,y,hq,hm,hd,he,hs⟩
  refine ⟨q,y,hq,hm,?_,he,hs⟩
  rcases he with hy | hy
  · simpa only [hy] using hd
  · rw [hy]
    exact dvd_mul_right _ _

/-- When p is new, its square is still missing. The following least novel
multiple j=p*t therefore has t≤p. Every prime in an older record for p*j
would have to be smaller than p and would have required j to occur earlier. -/
private theorem forcedFresh {xs : List ℕ} {p j : ℕ} (old : Recorded xs)
    (hp : p.Prime) (newPrime : p ∉ xs) (term : j=lnm (p::xs) p) :
    p*j ∉ j::p::xs := by
  obtain ⟨hj,hdiv,hnew,hsmall⟩ := leastSpec (p::xs) hp.pos
  rw [←term] at hj hdiv hnew hsmall
  have pp : p ≤ j := Nat.le_of_dvd hj hdiv
  have pbig := hp.one_lt
  have jlt : j < p*j := by simpa using Nat.mul_lt_mul_of_pos_right pbig hj
  have squareBig : p < p*p := by simpa using Nat.mul_lt_mul_of_pos_right pbig hp.pos
  have noSquare : p*p ∉ xs := by
    intro mem
    obtain ⟨q,_,hq,hmem,hd,_,_⟩ := dividesRecorded old mem (by omega)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp ((hq.dvd_mul.mp hd).elim id id)
    exact newPrime (eq ▸ hmem)
  have jle : j ≤ p*p := by
    by_contra! hl
    have mem := hsmall (p*p) (by positivity) (dvd_mul_right _ _) hl
    exact (List.mem_cons.mp mem).elim (by omega) noSquare
  obtain ⟨t,ht⟩ := hdiv
  have htpos : 0 < t := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at ht; omega
  have htbound : t ≤ p := by
    rw [ht] at jle
    exact Nat.le_of_mul_le_mul_left jle hp.pos
  intro mem
  rcases List.mem_cons.mp mem with h | mem
  · omega
  rcases List.mem_cons.mp mem with h | mem
  · omega
  obtain ⟨q,y,hq,hmem,hd,he,hsmaller⟩ := dividesRecorded old mem (by omega)
  have neq : q ≠ p := fun e => newPrime (e ▸ hmem)
  have nd : ¬q ∣ p := fun d => neq ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)
  have qj := (hq.dvd_mul.mp hd).resolve_left nd
  have qt : q ∣ t := (hq.dvd_mul.mp (ht ▸ qj)).resolve_left nd
  have qp : q < p := by have := Nat.le_of_dvd htpos qt; omega
  have jy : j < y := by
    rcases he with hy | hy
    · omega
    · by_contra! le
      have h1 := Nat.mul_le_mul_left q le
      have h2 := Nat.mul_lt_mul_of_pos_right qp hj
      omega
  exact hnew (List.mem_cons_of_mem _ (hsmaller j hj qj jy))

private structure State (j i : ℕ) (xs : List ℕ) : Prop where
  nodup : (j::i::xs).Nodup
  posHead : 0 < j
  posPrev : 0 < i
  records : Recorded (j::i::xs)
  tailRecords : Recorded (i::xs)
  olderRecords : Recorded xs
  primeHead : j.Prime → ¬i.Prime ∧ ¬j ∣ i
  afterPrime : i.Prime → j=lnm (i::xs) i

private theorem extend {j i x : ℕ} {xs : List ℕ} (s : State j i xs) (pos : 0 < x)
    (fresh : x ∉ j::i::xs) (record : Record (x::j::i::xs) x)
    (head : x.Prime → ¬j.Prime ∧ ¬x ∣ j)
    (after : j.Prime → x = lnm (j::i::xs) j) :
    State x j (i::xs) :=
  ⟨List.nodup_cons.mpr ⟨fresh,s.nodup⟩, pos, s.posHead, pushRecord s.records record,
    s.records, s.tailRecords, head, after⟩

private theorem progress {j i : ℕ} {xs : List ℕ} (s : State j i xs) :
    State (OMA.S_oeis_a367750.next (j::i::xs)) j (i::xs) := by
  let l := j::i::xs
  by_cases hj : j.Prime
  · obtain ⟨hi,nd⟩ := s.primeHead hj
    have hn : OMA.S_oeis_a367750.next (j::i::xs) = lnm l j := by
      simp [OMA.S_oeis_a367750.next,hi,hj,nd,l]
    rw [hn]
    obtain ⟨pos,dvd,fresh,-⟩ := leastSpec l hj.pos
    apply extend s pos fresh (ordinaryRecord l hj) _ (fun _ => rfl)
    intro prime
    have eq := (Nat.prime_dvd_prime_iff_eq hj prime).mp dvd
    exact (fresh (eq ▸ List.mem_cons_self)).elim
  · by_cases hi : i.Prime
    · have eq := s.afterPrime hi
      obtain ⟨pos,hd,fresh,smaller⟩ := leastSpec (i::xs) hi.pos
      rw [←eq] at pos hd fresh smaller
      have hn : OMA.S_oeis_a367750.next (j::i::xs) = i*j := by
        simp [OMA.S_oeis_a367750.next,hi,hj,hd]
      rw [hn]
      have newPrime := (List.nodup_cons.mp (List.nodup_cons.mp s.nodup).2).1
      have novel := forcedFresh s.olderRecords hi newPrime eq
      apply extend s (Nat.mul_pos hi.pos pos) novel _ _ (fun h => (hj h).elim)
      · refine Or.inr ⟨i,j,hi,by simp,hd,Or.inr rfl,?_⟩
        intro z hz hdiv hlt
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (smaller z hz hdiv hlt))
      · intro prime
        have e := (Nat.prime_dvd_prime_iff_eq hi prime).mp (dvd_mul_right i j)
        exact (novel (by simp [←e])).elim
    · let p := sInf {q : ℕ | q.Prime ∧ ¬q ∣ i*j}
      have setne : ({q : ℕ | q.Prime ∧ ¬q ∣ i*j} : Set ℕ).Nonempty := by
        obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (i*j+1)
        exact ⟨q,hprime,fun div => by have := Nat.le_of_dvd (Nat.mul_pos s.posPrev s.posHead) div; omega⟩
      obtain ⟨prime,nd⟩ : p.Prime ∧ ¬p ∣ i*j := Nat.sInf_mem setne
      have hn : OMA.S_oeis_a367750.next (j::i::xs) = lnm l p := by
        simp [OMA.S_oeis_a367750.next,hi,hj,p,l]
      rw [hn]
      obtain ⟨pos,hd,fresh,-⟩ := leastSpec l prime.pos
      apply extend s pos fresh (ordinaryRecord l prime) _ (fun h => (hj h).elim)
      intro ph
      have ep := (Nat.prime_dvd_prime_iff_eq prime ph).mp hd
      exact ⟨hj,fun div => nd (dvd_mul_of_dvd_right (ep ▸ div) _)⟩

private theorem initial : State 2 1 [] := by
  have one : Recorded [1] := by intro x hx; exact Or.inl (by simpa using hx)
  refine ⟨by decide,by decide,by decide,pushRecord one ?_,one,?_,?_,?_⟩
  · exact Or.inr ⟨2,2,by decide,by simp,dvd_refl _,Or.inl rfl,
      fun z hz hd hlt => by have := Nat.le_of_dvd hz hd; omega⟩
  · intro x hx
    simp at hx
  · decide
  · exact fun h => (Nat.not_prime_one h).elim

private theorem states (k : ℕ) : ∃ j i xs, terms k = j::i::xs ∧ State j i xs := by
  induction k with
  | zero => exact ⟨2,1,[],rfl,initial⟩
  | succ k ih =>
    obtain ⟨j,i,xs,h,s⟩ := ih
    exact ⟨_,j,i::xs,by rw [terms,h],progress s⟩

theorem termsNodup (k : ℕ) : (terms k).Nodup := by
  obtain ⟨j,i,xs,h,s⟩ := states k
  exact h ▸ s.nodup

end A367750Work

namespace A367750Index

open OMA.S_oeis_a367750

private theorem historyLength (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

private theorem historyPrefix (i j : ℕ) (h : i ≤ j) :
    (terms i).reverse <+: (terms j).reverse := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    change (terms i).reverse <+: (next (terms j) :: terms j).reverse
    rw [List.reverse_cons]
    exact ih.trans ⟨_, rfl⟩

private theorem aInHistory (n b : ℕ) (hn : n-1 ≤ b) :
    a n = (terms b).reverse[n-1]'(by rw [List.length_reverse, historyLength]; omega) := by
  have small : n-1 < (terms (n-1)).reverse.length := by
    rw [List.length_reverse, historyLength]; omega
  have e := (historyPrefix (n-1) b hn).getElem small
  simpa only [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small, Option.getD_some] using e

theorem injectivityOfNodup (h : ∀ k, (terms k).Nodup) : OMA.R_oeis_a367750_R1.H1 := by
  intro n m hn hm eq
  let b := max n m
  have hn' : n-1 ≤ b := by dsimp [b]; omega
  have hm' : m-1 ≤ b := by dsimp [b]; omega
  rw [aInHistory n b hn', aInHistory m b hm'] at eq
  have same := (List.getElem_inj (List.nodup_reverse.mpr (h b))).mp eq
  omega

end A367750Index

theorem OMA.solution : OMA.R_oeis_a367750_R1.H1 :=
  A367750Index.injectivityOfNodup A367750Work.termsNodup
