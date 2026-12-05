import OMAStatements.S_oeis_a083756

namespace OMA.R_oeis_a083756_R1

open OMA.S_oeis_a083756 Finset

/-- Height of the least simultaneously rough suffix at a fixed prime prefix. -/
def H1 : Prop := ∀ r : ℕ, r.Prime → ∀ B : ℕ, ∃ y : ℕ, B<y ∧
  let t := sInf {u : ℕ | y<u ∧ ∀ q : ℕ, q.Prime → q≤y → ¬q ∣ u ∧ ¬q ∣ concat10 r u}
  concat10 r t < (y+1)^2

/-- Number of successful tests of a fixed suffix along an infinite sequence of prime prefixes. -/
def H2 : Prop := (Set.range (fun n => concatList (seqRev n).reverse)).Infinite →
  (∀ n, (concatList (seqRev n).reverse).Prime) →
  ∀ p : ℕ, p.Prime → Odd p → p≠5 → ∃ N : ℕ,
    ((range p).filter (fun q => q.Prime ∧ Odd q ∧ q≠5)).card <
      ((range N).filter (fun n => (concat10 (concatList (seqRev n).reverse) p).Prime)).card

/-- The simultaneous local sieve has a solution of the required digit length.
The shift changes with the length, but the CRT modulus does not. -/
lemma local_suffix (r y B : ℕ) : ∃ t : ℕ, B<t ∧
    ∀ q : ℕ, q.Prime → q≤y → ¬q ∣ t ∧ ¬q ∣ concat10 r t := by
  let F := (range (y+1)).filter Nat.Prime
  let M := ∏ q ∈ F, q
  have nz : ∀ q ∈ F, q ≠ 0 := fun q h => (mem_filter.mp h).2.ne_zero
  have pair : (↑F : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) :=
    fun p hp q hq h => (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h
  have mp : 0<M := prod_pos (fun q h => Nat.pos_of_ne_zero (nz q h))
  let d := M+B+1
  let L := 10^d
  let C := r*10^(d+1)
  let u (q : ℕ) := if q ∣ C+1 then 2 else 1
  let s := Nat.chineseRemainderOfFinset u id F nz pair
  have bound : s.val<M := Nat.chineseRemainderOfFinset_lt_prod u id nz pair
  let t := s.val + M*(L/M+1)
  have huge : d < L := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤10) d)
  have lo : L≤t := by
    have h := Nat.mod_add_div L M
    have modlt := Nat.mod_lt L mp
    dsimp [t]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hi : t<10^(d+1) := by
    have h := Nat.mul_div_le L M
    change t<L*10
    dsimp [t]
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [d] at huge
    omega
  have len : (Nat.digits 10 t).length = d+1 := by
    have low := (Nat.lt_digits_length_iff (by decide : 1<10) t).mpr lo
    have up := (Nat.digits_length_le_iff (by decide : 1<10) t).mpr hi
    omega
  refine ⟨t,by dsimp [d] at huge; omega,?_⟩
  intro q hq qy
  have mem : q∈F := mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩
  have div : q ∣ M := dvd_prod_of_mem id mem
  have eq : t ≡ u q [MOD q] := (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left div _)).trans (s.property q mem)
  have eq' : concat10 r t ≡ C+u q [MOD q] := by simpa [concat10,len,C] using eq.add_left C
  rw [eq.dvd_iff (dvd_refl q),eq'.dvd_iff (dvd_refl q)]
  by_cases h : q ∣ C+1
  · have two : ¬q ∣ 2 := by
      intro bad
      have same := (Nat.prime_two.eq_one_or_self_of_dvd q bad).resolve_left hq.ne_one
      subst q
      have even : 2 ∣ C := by
        refine dvd_mul_of_dvd_right ?_ r
        rw [pow_succ]
        exact dvd_mul_of_dvd_right (by decide : 2∣10) _
      have := Nat.dvd_sub h even
      simp at this
    simp only [u,if_pos h]
    refine ⟨two,fun bad => hq.ne_one (Nat.dvd_one.mp ?_)⟩
    simpa using Nat.dvd_sub bad h
  · simp [u,h,hq.ne_one]

lemma prime_of_rough {m y : ℕ} (hm : 1 < m) (small : m<(y+1)^2)
    (rough : ∀ q : ℕ, q.Prime → q≤y → ¬q ∣ m) : m.Prime := by
  by_contra hc
  have hp := Nat.minFac_prime (by omega : m≠1)
  have bound : y < m.minFac := by by_contra! h; exact rough _ hp h (Nat.minFac_dvd m)
  have lo := Nat.pow_le_pow_left (show y+1 ≤ m.minFac by omega) 2
  have hi := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  omega

lemma extensions (h : H1) {r : ℕ} (hr : r.Prime) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ Odd p ∧ (concat10 r p).Prime := by
  obtain ⟨y,hy,size⟩ := h r hr (max B 2)
  let T := {u : ℕ | y<u ∧ ∀ q : ℕ, q.Prime → q≤y → ¬q ∣ u ∧ ¬q ∣ concat10 r u}
  have hm : sInf T ∈ T := Nat.sInf_mem (local_suffix r y y)
  let t := sInf T
  change concat10 r t < _ at size
  obtain ⟨lo,rough⟩ := hm
  change y<t at lo
  have le : t ≤ concat10 r t := by simp [concat10]
  have pt := prime_of_rough (by omega : 1<t) (le.trans_lt size) (fun q hp hy => (rough q hp hy).1)
  exact ⟨t,by omega,pt,pt.odd_of_ne_two (by omega),
    prime_of_rough (by omega) size (fun q hp hy => (rough q hp hy).2)⟩

lemma cons_step (n : ℕ) : seqRev (n+1)=a (n+1)::seqRev n := rfl

lemma prefix_step (n : ℕ) : concatList (seqRev (n+1)).reverse =
    concat10 (concatList (seqRev n).reverse) (a (n+1)) := by
  rw [cons_step]
  simp [concatList]

lemma choose_step (h : H1) (n : ℕ) (pre : (concatList (seqRev n).reverse).Prime) :
    let r := concatList (seqRev n).reverse
    (a (n+1)).Prime ∧ Odd (a (n+1)) ∧ a (n+1) ∉ seqRev n ∧
    (concat10 r (a (n+1))).Prime ∧
    ∀ p : ℕ, p.Prime → Odd p → p ∉ seqRev n → (concat10 r p).Prime → a (n+1)≤p := by
  let r := concatList (seqRev n).reverse
  let T := {p : ℕ | p.Prime ∧ Odd p ∧ p ∉ seqRev n ∧ (concat10 r p).Prime}
  obtain ⟨q,big,hq,odd,ext⟩ := extensions h pre ((seqRev n).toFinset.sup id)
  have ne : T.Nonempty := ⟨q,hq,odd,fun used => (not_le_of_gt big) (le_sup (f:=id) (List.mem_toFinset.mpr used)),ext⟩
  have hm := Nat.sInf_mem ne
  exact ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,fun p hp op fresh good =>
    Nat.sInf_le (show p ∈ T from ⟨hp,op,fresh,good⟩)⟩

lemma member {p n : ℕ} : p ∈ seqRev n ↔ ∃ j ≤ n, a j=p := by
  induction n with
  | zero => simp [seqRev,a,eq_comm]
  | succ n ih =>
    rw [cons_step,List.mem_cons,ih]
    constructor
    · rintro (he | ⟨j,hj,he⟩)
      · exact ⟨n+1,le_rfl,he.symm⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases eq : j=n+1
      · exact Or.inl (eq ▸ he.symm)
      · exact Or.inr ⟨j,by omega,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083756.main := by
  intro extension hits
  let R (n : ℕ) := concatList (seqRev n).reverse
  have primes (n : ℕ) : (R n).Prime := by
    induction n with
    | zero => decide
    | succ n ih =>
      change (concatList (seqRev (n+1)).reverse).Prime
      rw [prefix_step]
      exact (choose_step extension n ih).2.2.2.1
  have step := fun n => choose_step extension n (primes n)
  have mono : StrictMono R := strictMono_nat_of_lt_succ (fun n => by
    have positive := (step n).1.pos
    change R n < concatList (seqRev (n+1)).reverse
    rw [prefix_step,concat10]
    have h := Nat.le_mul_of_pos_right (R n) (by positivity : 0<10^(Nat.digits 10 (a (n+1))).length)
    change R n < R n*_+_
    omega)
  have distinct : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j e
    have never {u v : ℕ} (lt : u<v) : a (u+1) ≠ a (v+1) :=
      fun eq => (step v).2.2.1 (member.mpr ⟨u+1,lt,eq⟩)
    rcases lt_trichotomy i j with h | h | h
    · exact (never h e).elim
    · exact h
    · exact (never h e.symm).elim
  intro p hp op
  by_cases five : p=5
  · exact ⟨0,by simpa [five,a,seqRev]⟩
  obtain ⟨N,more⟩ := hits (Set.infinite_range_of_injective mono.injective) primes p hp op five
  by_contra! missing
  have size := card_le_card_of_injOn
    (s:=(range N).filter (fun n => (concat10 (R n) p).Prime))
    (t:=(range p).filter (fun q => q.Prime ∧ Odd q ∧ q≠5))
    (fun n => a (n+1)) (by
      intro n hn
      have good := (mem_filter.mp hn).2
      have sn := step n
      have fresh : p ∉ seqRev n := fun mem => by
        obtain ⟨j,_,eq⟩ := member.mp mem
        exact missing j eq
      have le := sn.2.2.2.2 p hp op fresh good
      have ne5 : a (n+1)≠5 := fun eq => sn.2.2.1 (member.mpr ⟨0,Nat.zero_le _,by simpa [a,seqRev] using eq.symm⟩)
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne le (missing _)),sn.1,sn.2.1,ne5⟩)
    distinct.injOn
  exact (not_le_of_gt more) size

end OMA.R_oeis_a083756_R1
