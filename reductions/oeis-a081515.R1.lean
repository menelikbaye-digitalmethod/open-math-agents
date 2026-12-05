import OMAStatements.S_oeis_a081515

namespace OMA.R_oeis_a081515_R1
open Finset OMA.S_oeis_a081515

/-- A finite prime-gap certificate. For each preceding candidate, one omitted
divisor has a larger cost than the distance from the triangular number. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 70 →
  ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧
    ∀ m : ℕ, n*(n+1)/2 ≤ m → m < q →
      ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ≤ n ∧ m+r < n*(n+1)/2+n+1

/-- A prime in a short interval at each remaining triangular number. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → ∃ q : ℕ, q.Prime ∧
  n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

lemma triangle (n : ℕ) : 2*(∑ x ∈ Icc 1 n, x) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.mul_add,ih]
    ring

/-- Exchanging the elements outside the intersection cannot reduce the sum
if each outgoing element is at most the common cutoff and each incoming
element is at least that cutoff. -/
lemma minimum_sum (A S : Finset ℕ) (c : ℕ) (card : A.card=S.card)
    (lo : ∀ x ∈ A, x ≤ c) (hi : ∀ x ∈ S, x ∉ A → c ≤ x) :
    ∑ x ∈ A, x ≤ ∑ x ∈ S, x := by
  let I := A ∩ S
  have ha : I ⊆ A := inter_subset_left
  have hs : I ⊆ S := inter_subset_right
  have size : (A \ I).card = (S \ I).card := by rw [card_sdiff_of_subset ha,card_sdiff_of_subset hs,card]
  have low : (∑ x ∈ A \ I, x) ≤ (A \ I).card*c := by
    simpa using sum_le_sum (s := A \ I) (g := fun _ => c) (fun x hx => lo x (mem_sdiff.mp hx).1)
  have high : (S \ I).card*c ≤ ∑ x ∈ S \ I, x := by
    apply le_trans (le_of_eq (by simp : (S \ I).card*c = ∑ _x ∈ S \ I, c))
    apply sum_le_sum
    intro x hx
    obtain ⟨hxS,hn⟩ := mem_sdiff.mp hx
    exact hi x hxS fun hxA => hn (mem_inter.mpr ⟨hxA,hxS⟩)
  rw [← sum_sdiff ha,← sum_sdiff hs]
  exact Nat.add_le_add_right (low.trans (size ▸ high)) _

lemma costs {n m : ℕ} (h : IsCoprimeSum n m) :
    n*(n+1)/2 ≤ m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r ≤ n →
    n*(n+1)/2+n+1 ≤ m+r := by
  obtain ⟨S,sc,pos,sum⟩ := h
  let I := Icc 1 n
  have ic : I.card=n := by simp [I]
  have tsum : ∑ x ∈ I, x = n*(n+1)/2 := by have := triangle n; dsimp [I]; omega
  have out (x : ℕ) (hx : x ∈ S) (hn : x ∉ I) : n+1 ≤ x := by
    have := (pos x hx).1
    by_contra! lt
    exact hn (mem_Icc.mpr ⟨by omega,by omega⟩)
  constructor
  · rw [← tsum,← sum]
    exact minimum_sum I S n (ic.trans sc.symm) (fun x hx => (mem_Icc.mp hx).2)
      fun x hx hn => (Nat.le_succ n).trans (out x hx hn)
  intro r hr hd le
  have rin : r ∈ I := mem_Icc.mpr ⟨hr.one_le,le⟩
  have rout : r ∉ S := fun hs => (hr.coprime_iff_not_dvd.mp (pos r hs).2) hd
  let J := insert (n+1) (I.erase r)
  have new : n+1 ∉ I.erase r := by simp [I]
  have ec := card_erase_add_one rin
  have jc : J.card=S.card := by simp only [J,card_insert_of_notMem new]; omega
  have jl (x : ℕ) (hx : x ∈ J) : x ≤ n+1 := by
    rcases mem_insert.mp hx with eq|old
    · omega
    · exact ((mem_Icc.mp (mem_erase.mp old).2).2).trans (by omega)
  have bound := minimum_sum J S (n+1) jc jl (fun x hx notJ =>
    out x hx fun hi => notJ (mem_insert_of_mem (mem_erase.mpr ⟨fun e => rout (e ▸ hx),hi⟩)))
  have se := sum_erase_add I (fun x : ℕ => x) rin
  simp only [J,sum_insert new] at bound
  omega

lemma prime_sum {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (ht : n*(n+1)/2 ≤ q) :
    IsCoprimeSum n q := by
  let I := Icc 1 n
  let T := n*(n+1)/2
  let b := n+(q-T)
  have sq := triangle n
  have tsum : ∑ x ∈ I, x = T := by dsimp [I,T]; omega
  have nt : n < T := by dsimp [T]; nlinarith [Nat.div_add_mod (n*(n+1)) 2, Nat.mod_lt (n*(n+1)) (by decide : 0<2), Nat.mul_le_mul_left n hn]
  have bge : n ≤ b := by simp [b]
  have blt : b < q := by dsimp [b]; change T ≤ q at ht; omega
  have nin : n ∈ I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have bnot : b ∉ I.erase n := by
    intro h
    obtain ⟨ne,hi⟩ := mem_erase.mp h
    exact ne (le_antisymm (mem_Icc.mp hi).2 bge)
  refine ⟨insert b (I.erase n),?_,?_,?_⟩
  · rw [card_insert_of_notMem bnot,card_erase_add_one nin]
    simp [I]
  · intro x hx
    have bounds : 0 < x ∧ x < q := by
      rcases mem_insert.mp hx with rfl|mem
      · omega
      · obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_erase.mp mem).2
        omega
    exact ⟨bounds.1,(hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bounds.1 bounds.2)).symm⟩
  · rw [sum_insert bnot]
    have := sum_erase_add I (fun x : ℕ => x) nin
    change T ≤ q at ht
    dsimp only [b]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081515.main := by
  intro small large n hn ⟨gt,composite⟩
  by_cases one : n=1
  · subst n
    have witness : IsCoprimeSum 1 1 := ⟨{1},by simp,by simp,by simp⟩
    exact (Nat.not_lt_of_ge (Nat.sInf_le (s := {m | IsCoprimeSum 1 m}) witness)) gt
  have hn2 : 2 ≤ n := by omega
  have use_q (q : ℕ) (prime : q.Prime) (ge : n*(n+1)/2 ≤ q) :
      a n < q ∧ IsCoprimeSum n (a n) := by
    have w := prime_sum hn2 prime ge
    have ub : a n ≤ q := Nat.sInf_le (s := {m | IsCoprimeSum n m}) w
    exact ⟨lt_of_le_of_ne ub (fun eq => composite (eq ▸ prime)),Nat.sInf_mem (s := {m | IsCoprimeSum n m}) ⟨q,w⟩⟩
  by_cases low : n ≤ 70
  · obtain ⟨q,hq,ge,cert⟩ := small n hn2 low
    obtain ⟨lt,w⟩ := use_q q hq ge
    obtain ⟨r,hr,hd,le,bad⟩ := cert _ (costs w).1 lt
    exact bad.not_ge ((costs w).2 r hr hd le)
  obtain ⟨q,hq,ge,ub⟩ := large n (by omega)
  obtain ⟨lt,w⟩ := use_q q hq ge
  let r := (a n).minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rs : r^2 ≤ a n := Nat.minFac_sq_le_self (by omega) composite
  have upper : 4*r ≤ 3*n := by
    by_contra! bad
    have sq := Nat.mul_self_le_mul_self (show 3*n ≤ 4*r by omega)
    have quad := Nat.mul_le_mul_left n (show 12 ≤ n by omega)
    have half := Nat.div_mul_le_self (n*(n+1)) 2
    have quarter := Nat.div_mul_le_self n 4
    nlinarith
  have cost := (costs w).2 r rp (Nat.minFac_dvd _) (by omega)
  omega

end OMA.R_oeis_a081515_R1
