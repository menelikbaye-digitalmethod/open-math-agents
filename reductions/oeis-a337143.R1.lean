import OMAStatements.S_oeis_a337143
import Mathlib.Data.Nat.Digits.Lemmas

namespace OMA.R_oeis_a337143_R1
open Finset

/-- Finite certificates for the listed terms. -/
def H1 : Prop := ∀ k ∈ ({5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,4132,
    9828,9832,10662,10666,562576,562578} : Finset ℕ), 0<k ∧ (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card=4

/-- Exclusion needs only the four possible factorizations of k+1 and a bounded digit search. -/
def H2 : Prop := ∀ k : ℕ, 0<k → ((k+1).Prime ∨ (∃ p, Nat.Prime p ∧ ((k+1)=p*p ∨ (k+1)=2*p)) ∨ (k+1)=8) → k ∉ ({5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,4132,
    9828,9832,10662,10666,562576,562578} : Finset ℕ) →
  (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card ≠ 4

lemma last_digit {b k : ℕ} (hb : 2 ≤ b) : b ∣ k+1 ↔ b-1=k%b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (show 1<b by omega)]
  have lt := Nat.mod_lt k (by omega : 0<b)
  by_cases h : k%b+1=b
  · simp [h]; omega
  · rw [Nat.mod_eq_of_lt (by omega : k%b+1<b)]; omega

lemma mem_bases {b k : ℕ} (hk : 0<k) : b ∈ ((k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k)) ↔ 2≤b ∧ b-1 ∈ Nat.digits b k := by
  simp only [mem_union,mem_erase,Nat.mem_divisors,
    mem_filter,mem_Icc]
  constructor
  · rintro (⟨hne,hd,_⟩ | ⟨⟨hb,_⟩,_,hm⟩)
    · have pos : 0<b := Nat.pos_of_dvd_of_pos hd (by omega : 0<k+1)
      have hb : 2≤b := by omega
      exact ⟨hb,by rw [Nat.digits_def' hb hk]; exact List.mem_cons.mpr (.inl ((last_digit hb).mp hd))⟩
    · exact ⟨hb,hm⟩
  · rintro ⟨hb,hm⟩
    by_cases hd : b ∣ k+1
    · exact .inl ⟨by omega,hd,by omega⟩
    refine .inr ⟨⟨hb,?_⟩,hd,hm⟩
    by_contra! h
    have hs : k < (b-1)*(b-1) := Nat.sqrt_lt.mp (by omega)
    have hq : k/b < b-1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (hs.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    rw [Nat.digits_def' hb hk,List.mem_cons] at hm
    rcases hm with h|h
    · exact hd ((last_digit hb).mpr h)
    · by_cases z : k/b=0
      · simp [z] at h
      · rw [Nat.digits_of_lt b _ z (by omega)] at h
        simp at h
        omega

lemma count {k : ℕ} : ((k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k)).card + 1 = (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card := by
  have disj : Disjoint ((k+1).divisors.erase 1) ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k) := by
    refine disjoint_left.mpr fun b hb he => ?_
    exact (mem_filter.mp he).2.1 (Nat.dvd_of_mem_divisors (mem_of_mem_erase hb))
  rw [card_union_of_disjoint disj]
  have := card_erase_add_one (Nat.one_mem_divisors.mpr (show k+1≠0 by omega))
  omega

lemma factor_shapes {k : ℕ} (hk : 0<k) (hc : ((k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k)).card=3) :
    ((k+1).Prime ∨ (∃ p, Nat.Prime p ∧ ((k+1)=p*p ∨ (k+1)=2*p)) ∨ (k+1)=8) := by
  let B := ((k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k))
  change B.card=3 at hc
  let N := k+1
  have hN : 2≤N := by dsimp [N]; omega
  have dvdmem {d : ℕ} (h : 2≤d) (hd : d ∣ N) : d ∈ B :=
    mem_union_left _ (mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩)
  have two : 2 ∈ B := by
    apply (mem_bases hk).mpr
    let L := Nat.digits 2 k
    have hL : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne'
    have mem := List.getLast_mem hL
    have nz := Nat.getLast_digit_ne_zero 2 hk.ne'
    have lt : L.getLast hL < 2 := Nat.digits_lt_base (by decide : 1<2) mem
    change L.getLast hL ≠ 0 at nz
    rw [show L.getLast hL=1 by omega] at mem
    exact ⟨by decide,mem⟩
  have four {a b c : ℕ} (ha : 2<a) (hb : a<b) (hc' : b<c)
      (da : a ∣ N) (db : b ∣ N) (dc : c ∣ N) : False := by
    have sub : ({2,a,b,c} : Finset ℕ) ⊆ B := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact two
      · exact dvdmem (by omega) da
      · exact dvdmem (by omega) db
      · exact dvdmem (by omega) dc
    have bound := card_le_card sub
    simp [show 2≠a by omega,show 2≠b by omega,show 2≠c by omega,
      show a≠b by omega,show a≠c by omega,show b≠c by omega,hc] at bound
  change (N.Prime ∨ (∃ p, Nat.Prime p ∧ (N=p*p ∨ N=2*p)) ∨ N=8)
  by_cases hn : N.Prime
  · exact .inl hn
  by_cases he : 2 ∣ N
  · obtain ⟨m,hm⟩ := he
    by_cases hp : m.Prime
    · exact .inr (.inl ⟨m,hp,.inr hm⟩)
    by_cases small : m≤4
    · interval_cases m <;> simp_all [Nat.prime_two,Nat.prime_three]
    obtain ⟨d,hd,hd2,hdm⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have dm : m ∣ N := ⟨2,by omega⟩
    by_cases e : d=2
    · subst d
      obtain ⟨x,hx⟩ := hd
      exact (four (a:=4) (b:=m) (c:=N) (by decide) (by omega) (by omega)
        ⟨x,by omega⟩ dm dvd_rfl).elim
    · exact (four (by omega : 2<d) hdm (by omega : m<N) (hd.trans dm) dm dvd_rfl).elim
  · let p := N.minFac
    let t := N/p
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ N := Nat.minFac_dvd _
    have pt : p≤t := Nat.minFac_le_div (by omega) hn
    have hprod : t*p=N := Nat.div_mul_cancel hd
    have p2 : 2<p := lt_of_le_of_ne hp.two_le (fun e => he (e ▸ hd))
    by_cases e : p=t
    · exact .inr (.inl ⟨p,hp,.inl (by simpa [← e] using hprod.symm)⟩)
    · exact (four p2 (by omega : p<t) (by nlinarith : t<N) hd ⟨p,by nlinarith⟩ dvd_rfl).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337143.main := by
  intro inside outside
  let listed := ({5,6,8,9,12,16,18,28,37,81,85,88,130,150,262,810,1030,1032,4132,
    9828,9832,10662,10666,562576,562578} : Finset ℕ)
  ext k
  let B := ((k+1).divisors.erase 1 ∪ ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k))
  change (0<k ∧ Set.ncard {b : ℕ | 2≤b ∧ b-1 ∈ Nat.digits b k}=3) ↔ k ∈ listed
  have coeff (hk : 0<k) : {b : ℕ | 2≤b ∧ b-1 ∈ Nat.digits b k} = (B : Set ℕ) :=
    Set.ext fun _ => (mem_bases hk).symm
  have totals := count (k:=k)
  change B.card+1=_ at totals
  constructor
  · rintro ⟨hk,hc⟩
    rw [coeff hk,Set.ncard_coe_finset] at hc
    by_contra h
    exact outside k hk (factor_shapes hk hc) h (by omega)
  · intro h
    obtain ⟨hk,hc⟩ := inside k h
    refine ⟨hk,?_⟩
    rw [coeff hk,Set.ncard_coe_finset]
    omega

end OMA.R_oeis_a337143_R1
