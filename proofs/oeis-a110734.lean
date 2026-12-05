import OMAStatements.S_oeis_a110734
import Mathlib

namespace OctDigits
lemma digits_rep (k : ℕ) : Nat.digits 10 (10^k-1) = List.replicate k 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 10^k := by positivity
    have h : 10^(k+1)-1 = 9+10*(10^k-1) := by rw [pow_succ]; omega
    rw [h, Nat.digits_add 10 (by norm_num) 9 (10^k-1) (by norm_num) (by left; norm_num), ih]
    rfl
lemma combined (l : List ℕ) :
    Nat.ofDigits 100 (List.replicate (l.length+1) 9) + 10*Nat.ofDigits 100 l =
      Nat.ofDigits 100 (l.map (fun d => 9+10*d) ++ [9]) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.cons_append, Nat.ofDigits_cons]
    simp only [List.replicate_succ, Nat.ofDigits_cons] at ih
    omega
lemma no_dvd (D H L : ℕ) (hD : 100 ≤ D) (hD10 : D%10=0)
    (hH : H<D-1) (hL : L<D) (hH10 : H%10=9) (hL10 : L%10=9) :
    ¬ (D-1) ∣ L+D*H := by
  rintro ⟨q,hq⟩
  have hs : D-1+1=D := by omega
  have hqH : H ≤ q := by nlinarith
  have he : q-H+H=q := by omega
  have heq : L+H=(D-1)*(q-H) := by nlinarith
  have hpos : 0 < L+H := by omega
  have hbig : 0 < D-1 := by omega
  have hone : q-H=1 := by nlinarith
  have hsum : L+H=D-1 := by simpa [hone] using heq
  omega
lemma units (l : List ℕ) (hn : l ≠ []) (h : ∀ x ∈ l, x%10=9) :
    Nat.ofDigits 100 l % 10 = 9 := by
  cases l with
  | nil => contradiction
  | cons a l =>
    have ha := h a (by simp)
    rw [Nat.ofDigits_cons]
    omega

lemma word_no_dvd (r : ℕ) (hr : 1 ≤ r) (l : List ℕ)
    (hlen : l.length+1=2*r) (hd : ∀ d ∈ l, d<10) :
    ¬ (100^r-1) ∣ Nat.ofDigits 100 (l.map (fun d => 9+10*d) ++ [9]) := by
  let w := l.map (fun d => 9+10*d)
  let v := w++[9]
  have hwlen : w.length+1=2*r := by simpa [w] using hlen
  have hvlen : v.length=2*r := by simp [v]; omega
  have hb : ∀ x ∈ v, x<100 := by
    intro x hx
    simp only [v,w,List.mem_append,List.mem_map,List.mem_singleton] at hx
    rcases hx with ⟨d,hdmem,rfl⟩ | rfl
    · have h := hd d hdmem; omega
    · omega
  have hu : ∀ x ∈ v, x%10=9 := by
    intro x hx
    simp only [v,w,List.mem_append,List.mem_map,List.mem_singleton] at hx
    rcases hx with ⟨d,hdmem,rfl⟩ | rfl <;> omega
  let L := Nat.ofDigits 100 (v.take r)
  let H := Nat.ofDigits 100 (v.drop r)
  have htlen : (v.take r).length=r := by simp [hvlen]; omega
  have hdlen : (v.drop r).length=r := by simp [hvlen]; omega
  have htne : v.take r ≠ [] := by intro h; have := congrArg List.length h; simp [htlen] at this; omega
  have hdne : v.drop r ≠ [] := by intro h; have := congrArg List.length h; simp [hdlen] at this; omega
  have hL10 : L%10=9 := units _ htne (fun x hx => hu x (List.mem_of_mem_take hx))
  have hH10 : H%10=9 := units _ hdne (fun x hx => hu x (List.mem_of_mem_drop hx))
  have hL : L<100^r := by
    simpa [L,htlen] using (Nat.ofDigits_lt_base_pow_length (by norm_num : 1<100)
      (l := v.take r) (fun x hx => hb x (List.mem_of_mem_take hx)))
  have hdrop : v.drop r = w.drop r ++ [9] := by
    simp [v,List.drop_append,show r ≤ w.length by omega]
  have hwdrop : (w.drop r).length+1=r := by simp [List.length_drop]; omega
  have hwb : ∀ x ∈ w.drop r, x<100 := by
    intro x hx
    apply hb x
    simp only [v,List.mem_append]
    exact Or.inl (List.mem_of_mem_drop hx)
  have hwbnd := Nat.ofDigits_lt_base_pow_length (by norm_num : 1<100) hwb
  have hp : 0 < 100^((w.drop r).length) := by positivity
  have hH : H<100^r-1 := by
    dsimp only [H]
    rw [hdrop,Nat.ofDigits_append,Nat.ofDigits_singleton]
    have he : 100^r=100^((w.drop r).length)*100 := by rw [←pow_succ]; congr 1; omega
    rw [he]
    omega
  have hD : 100 ≤ 100^r := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 100) hr
    simpa using h
  have hD10 : 100^r%10=0 := by
    obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := by use r-1; omega
    simp [pow_succ, Nat.mul_mod]
  have hm : Nat.ofDigits 100 v = L+100^r*H := by
    conv_lhs => rw [← List.take_append_drop r v]
    rw [Nat.ofDigits_append,htlen]
  change ¬ (100^r-1) ∣ Nat.ofDigits 100 v
  rw [hm]
  exact no_dvd _ _ _ hD hD10 hH hL hH10 hL10
lemma not_has (r : ℕ) (hr : 1 ≤ r) :
    ¬ OMA.S_oeis_a110734.HasInsertedMultiple (10^(2*r)-1) := by
  rintro ⟨l,hlen,hd,hdiv⟩
  rw [digits_rep,List.length_replicate] at hlen
  rw [digits_rep] at hdiv
  have hp : 100^r=10^(2*r) := by
    rw [pow_mul]
    norm_num
  rw [← hp, ← hlen, combined] at hdiv
  exact word_no_dvd r hr l hlen hd hdiv

lemma disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  rintro ⟨N,hN⟩
  let r := N+1
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hp : 2^r ≤ 100^r := by gcongr; norm_num
  have ht : r < 2^r := Nat.lt_two_pow_self
  have hlarge : N ≤ 100^r-1 := by dsimp [r] at *; omega
  have hpos : 0 < 100^r-1 := by dsimp [r] at *; omega
  have he : 100^r=10^(2*r) := by rw [pow_mul]; norm_num
  have hf := hN (100^r-1) hlarge hpos
  rw [he] at hf
  exact not_has r hr hf
end OctDigits

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  exact OctDigits.disproof