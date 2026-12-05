import OMAStatements.S_oeis_a001227

-- Omar E. Pol's identities, statement @rot13maxi.
-- Alternative to the valuation-chain argument by @surrenderyourfreedom
-- (incumbent aa8fac121b75fe4a00c8be708ec7ef16aa9d9ca9).
open Finset OMA.S_oeis_a001227

private theorem mirror {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (2*d^2<n ↔ 2*n<(n/d)^2) ∧ (¬ 2*d ∣ n ↔ Odd (n/d)) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have he := Nat.div_mul_cancel hd
  have he0 : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hn hd) hd0
  have h : 2*d < n/d ↔ 2*d^2<n := by
    constructor
    · intro h
      have := Nat.mul_lt_mul_of_pos_right h hd0
      nlinarith
    · intro h
      exact Nat.lt_of_mul_lt_mul_right (show (2*d)*d < (n/d)*d by nlinarith only [h,he])
  refine ⟨?_, ?_⟩
  · rw [← h]
    constructor
    · intro h
      have := Nat.mul_lt_mul_of_pos_right h he0
      nlinarith
    · intro h
      exact Nat.lt_of_mul_lt_mul_right (show (2*d)*(n/d) < (n/d)*(n/d) by nlinarith only [h,he])
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.dvd_div_iff_mul_dvd hd, mul_comm d 2]

theorem OMA.solution : type_of% @OMA.S_oeis_a001227.main := by
  intro n hn
  have hn0 : 0<n := by omega
  let L := n.divisors.filter fun d=>d^2<2*n
  let S := n.divisors.filter fun d=>2*d^2<n
  let D := S.filter fun d=>2*d ∣ n
  let C := S.filter fun d=>¬ 2*d ∣ n
  have a : A082647 n+(L.filter Even).card=L.card := by
    have h := card_filter_add_card_filter_not (s:=L) Even
    have e : L.filter (fun d=>¬ Even d) = (n.divisors.filter fun d=>Odd d ∧ d^2<2*n) := by
      ext d; simp [L, Nat.not_even_iff_odd, and_left_comm, and_assoc, and_comm]
    rw [e] at h
    unfold A082647
    omega
  have b : S.card+A067742 n=L.card := by
    have h := card_filter_add_card_filter_not (s:=L) (fun d=>2*d^2<n)
    have e : L.filter (fun d=>2*d^2<n)=S := by
      ext d; simp only [L,S,mem_filter]
      constructor
      · rintro ⟨⟨hd,_⟩,h⟩; exact ⟨hd,h⟩
      · rintro ⟨hd,h⟩; exact ⟨⟨hd,by omega⟩,h⟩
    have f : L.filter (fun d=>¬ 2*d^2<n)=n.divisors.filter (fun d=>n≤2*d^2 ∧ d^2<2*n) := by
      ext d; simp only [L,mem_filter]
      constructor
      · rintro ⟨⟨hd,hlt⟩,h⟩; exact ⟨hd,by omega,hlt⟩
      · rintro ⟨hd,h,hlt⟩; exact ⟨⟨hd,hlt⟩,by omega⟩
    rw [e,f] at h
    exact h
  have c : D.card+C.card=S.card := card_filter_add_card_filter_not _
  have e : D.card=(L.filter Even).card := by
    apply card_bij (fun d _=>2*d)
    · intro d hd
      simp only [D,S,L,mem_filter,Nat.mem_divisors] at hd ⊢
      exact ⟨⟨⟨hd.2,hn0.ne'⟩,by nlinarith [hd.1.2]⟩,⟨d,by ring⟩⟩
    · intro d _ f _ h
      omega
    · intro d hd
      simp only [L,mem_filter,Nat.mem_divisors] at hd
      obtain ⟨k,hk⟩ := hd.2
      have h : d=2*k := by omega
      refine ⟨k,?_,h.symm⟩
      simp only [D,S,mem_filter,Nat.mem_divisors]
      rw [h] at hd
      exact ⟨⟨⟨(dvd_mul_left k 2).trans hd.1.1.1,hn0.ne'⟩,by nlinarith [hd.1.2]⟩,hd.1.1.1⟩
  have f : C.card=A131576 n := by
    unfold A131576
    apply card_bij' (fun d _=>n/d) (fun d _=>n/d)
    · intro d hd
      simp only [C,S,mem_filter,Nat.mem_divisors] at hd ⊢
      have h := mirror hn0 hd.1.1.1
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1.1,hn0.ne'⟩,h.2.mp hd.2,h.1.mp hd.1.2⟩
    · intro d hd
      simp only [C,S,mem_filter,Nat.mem_divisors] at hd ⊢
      have he := Nat.div_dvd_of_dvd hd.1.1
      have h := mirror hn0 he
      rw [Nat.div_div_self hd.1.1 hn0.ne'] at h
      exact ⟨⟨⟨he,hn0.ne'⟩,h.1.mpr hd.2.2⟩,h.2.mpr hd.2.1⟩
    · intro d hd
      simp only [C,S,mem_filter,Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1.1 hn0.ne'
    · intro d hd
      simp only [mem_filter,Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn0.ne'
  have g : A082647 n+A131576 n=A001227 n := by
    unfold A001227 A082647 A131576
    have h := card_filter_add_card_filter_not (s:=n.divisors.filter Odd) (fun d=>d^2<2*n)
    rw [filter_filter,filter_filter] at h
    have eq : n.divisors.filter (fun d=>Odd d ∧ ¬ d^2<2*n) =
        n.divisors.filter (fun d=>Odd d ∧ 2*n<d^2) := by
      ext d
      simp only [mem_filter]
      constructor
      · rintro ⟨hd,ho,hge⟩
        have hne : d^2≠2*n := by
          intro h; have hp : Odd (d^2) := ho.pow; rw [h] at hp
          exact (Nat.not_even_iff_odd.mpr hp) ⟨n,by ring⟩
        exact ⟨hd,ho,by omega⟩
      · rintro ⟨hd,ho,hlt⟩; exact ⟨hd,ho,by omega⟩
    rw [eq] at h
    exact h
  omega
