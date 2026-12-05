import OMAStatements.S_oeis_a089771

namespace OMA.R_oeis_a089771_R1

open OMA.S_oeis_a089771 Finset

/-- Integer tests for certificates in the range of Robert Israel's OEIS table. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 234 → ∃ p : ℕ, p.Prime ∧
  (Nat.digits 10 p).length = n ∧ ∀ i l : ℕ, 0 < l → i+l ≤ n → l < n →
    ¬ (p / 10^i % 10^l).Prime

/-- A lower bound for prime powers in a language with no prime proper blocks.
The residue tests remove square and cube values. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 234 < n →
    10^((n+4)/5)*(4*n) < ((range (10^n)).filter fun x =>
      (Nat.digits 10 x).length = n ∧
      (∃ L : List ℕ, Nat.digits 10 x = 9 :: (L ++ [4]) ∧ ∀ d ∈ L, d=0 ∨ d=6) ∧
      x%8 = 5 ∧ (x%9 = 4 ∨ x%9 = 7) ∧ IsPrimePow x).card

lemma value (L : List ℕ) : ofDigits L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons d L ih => simp [ofDigits,Nat.ofDigits,ih]

lemma block_value (p i l : ℕ) :
    ofDigits (((Nat.digits 10 p).drop i).take l) = p / 10^i % 10^l := by
  rw [value,Nat.self_div_pow_eq_ofDigits_drop i p (by decide),
    Nat.ofDigits_mod_pow_eq_ofDigits_take l (by decide)]
  exact fun _ hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hd)

lemma divisible_by_three (L : List ℕ) (digits : ∀ d ∈ L, d=0 ∨ d=6) : 3 ∣ ofDigits L := by
  induction L with
  | nil => exact dvd_zero _
  | cons d L ih =>
    have h := ih (fun t ht => digits t (by simp [ht]))
    have hd := digits d (by simp)
    simp only [ofDigits]
    omega

lemma even_block (L : List ℕ) (digits : ∀ d ∈ L, d=0 ∨ d=4 ∨ d=6) :
    ¬ (ofDigits L).Prime := by
  cases L with
  | nil => decide
  | cons d L =>
    have hd := digits d (by simp)
    intro hp
    change (d+10*ofDigits L).Prime at hp
    have eq := hp.even_iff.mp (show Even (d+10*ofDigits L) by rw [even_iff_two_dvd]; omega)
    omega

lemma safe {p : ℕ} {L : List ℕ} (form : Nat.digits 10 p = 9 :: (L ++ [4]))
    (digits : ∀ d ∈ L, d=0 ∨ d=6) : ¬ HasPrimeSubstring p := by
  rintro ⟨i,hi,j,hj,hij,proper,prime⟩
  rw [form] at prime proper hj
  have jb := mem_range.mp hj
  cases i with
  | zero =>
    have neq : j ≠ L.length+2 := by simpa using proper
    simp only [List.length_cons,List.length_append,List.length_nil] at jb
    have bound : j ≤ (9 :: L).length := by simp; omega
    rw [List.drop_zero, Nat.sub_zero,
      show 9 :: (L++[4]) = (9::L)++[4] from rfl, List.take_append_of_le_length bound] at prime
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [List.take_succ_cons,ofDigits] at prime
    have div := divisible_by_three (L.take s) (fun d hd => digits d (List.mem_of_mem_take hd))
    have eq := (prime.eq_one_or_self_of_dvd 3 (by omega)).resolve_left (by decide)
    omega
  | succ i =>
    apply even_block _ _ prime
    intro d hd
    have mem : d ∈ L++[4] := List.mem_of_mem_drop (List.mem_of_mem_take hd)
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with h | rfl
    · have := digits d h
      omega
    · simp

lemma high_power {n x : ℕ} (hx : x < 10^n) (pp : IsPrimePow x) (comp : ¬ x.Prime)
    (eight : x%8 = 5) (nine : x%9 = 4 ∨ x%9 = 7) :
    ∃ b e : ℕ, b < 10^((n+4)/5) ∧ e < 4*n ∧ x=b^e := by
  obtain ⟨b,e,hb,he,rfl⟩ := (isPrimePow_nat_iff x).mp pp
  have nsq (t : ℕ) : t^2%8 ≠ 5 := by
    rw [Nat.pow_mod]
    have lt := Nat.mod_lt t (by decide : 0<8)
    interval_cases t%8 <;> decide
  have ncu (t : ℕ) : t^3%9 ≠ 4 ∧ t^3%9 ≠ 7 := by
    rw [Nat.pow_mod]
    have lt := Nat.mod_lt t (by decide : 0<9)
    interval_cases t%9 <;> decide
  have large : 5 ≤ e := by
    by_contra! lt
    interval_cases e
    · exact comp (by simpa using hb)
    · exact nsq b eight
    · exact nine.elim (ncu b).1 (ncu b).2
    · apply nsq (b^2)
      simpa [← pow_mul] using eight
  have bound : b < 10^((n+4)/5) := by
    by_contra! le
    have lo := Nat.pow_le_pow_left le 5
    rw [← pow_mul] at lo
    have up := Nat.pow_le_pow_right hb.pos large
    have nle : n ≤ (n+4)/5*5 := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<10) nle).trans (lo.trans up))) hx
  have exp : e < 4*n := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left hb.two_le e).trans_lt hx).trans_le
      (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) n)
  exact ⟨b,e,bound,exp,rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089771.main := by
  classical
  intro table supply n hn
  suffices witness : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length=n ∧ ¬ HasPrimeSubstring p by
    obtain ⟨p,hp,hl,hs⟩ := witness
    apply hp.pos.trans_le
    apply le_csSup (a := p)
    · refine ⟨10^n,?_⟩
      intro t ht
      exact (Nat.lt_base_pow_length_digits (b:=10) (m:=t) (by decide)).le.trans (by rw [ht.2.1])
    · exact ⟨hp,hl,hs⟩
  by_cases short : n ≤ 234
  · obtain ⟨p,hp,len,test⟩ := table n hn short
    refine ⟨p,hp,len,?_⟩
    rintro ⟨i,hi,j,hj,hij,proper,prime⟩
    rw [block_value] at prime
    rw [len] at proper hj
    have lim := mem_range.mp hj
    exact test i (j-i) (by omega) (by omega) (by
      by_contra! h
      exact proper (Prod.ext (by omega) (by omega))) prime
  let S := (range (10^n)).filter fun x =>
    (Nat.digits 10 x).length=n ∧
    (∃ L : List ℕ, Nat.digits 10 x = 9 :: (L++[4]) ∧ ∀ d ∈ L, d=0 ∨ d=6) ∧
    x%8=5 ∧ (x%9=4 ∨ x%9=7) ∧ IsPrimePow x
  have hs : 10^((n+4)/5)*(4*n) < S.card := supply n (by omega)
  by_contra no
  let box := range (10^((n+4)/5)) ×ˢ range (4*n)
  have sub : S ⊆ box.image (fun t : ℕ × ℕ => t.1^t.2) := by
    intro x mem
    obtain ⟨hr,len,⟨L,form,digits⟩,h8,h9,pp⟩ := mem_filter.mp mem
    have comp : ¬ x.Prime := fun hp => no ⟨x,hp,len,safe form digits⟩
    obtain ⟨b,e,lo,hi,eq⟩ := high_power (mem_range.mp hr) pp comp h8 h9
    exact mem_image.mpr ⟨(b,e),mem_product.mpr ⟨mem_range.mpr lo,mem_range.mpr hi⟩,eq.symm⟩
  have size := (card_le_card sub).trans card_image_le
  simp [box] at size
  omega

end OMA.R_oeis_a089771_R1
