import OMAStatements.S_mo_388795
import Mathlib.Tactic

namespace OMA.R_mo_388795_R2
open OMA.S_mo_388795


private theorem periodic (n d : ℕ) (hd : 0 < d) : ((n ^ 2 - n + 4) / 2) % d = (((n%(2*d)) ^ 2 - (n%(2*d)) + 4) / 2) % d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n<2*d
    · rw [Nat.mod_eq_of_lt hlt]
    let b := n-2*d
    have he : n=b+2*d := by dsimp [b]; omega
    have hb : b<n := by dsimp [b]; omega
    have hsq : b≤b^2 := Nat.le_self_pow (by decide : 2≠0) b
    have hsq' : n≤n^2 := Nat.le_self_pow (by decide : 2≠0) n
    have heq : n^2-n+4 = (b^2-b+4)+2*(d*(2*b+2*d-1)) := by
      have h₁ := Nat.sub_add_cancel hsq
      have h₂ := Nat.sub_add_cancel hsq'
      have h₃ : 2*b+2*d-1+1 = 2*b+2*d := by omega
      rw [he] at h₂ ⊢
      nlinarith [congrArg (fun z : ℕ => 2*d*z) h₃]
    have shift : ((n ^ 2 - n + 4) / 2) = ((b ^ 2 - b + 4) / 2) + d*(2*b+2*d-1) := by rw [heq]; omega
    have per : n%(2*d)=b%(2*d) := by rw [he,Nat.add_mod_right]
    rw [shift,Nat.add_mul_mod_self_left,per,ih b hb]


private theorem upper_bound {a L d : ℕ} (hd : 0<d) (hl : ∀ n ∈ Finset.Icc a (a+L-1),
    (((n ^ 2 - n + 4) / 2)).Prime → Nat.Coprime (((n ^ 2 - n + 4) / 2)) d) (hL : 0<L) : C a (a+L-1) ≤ ((Finset.range L).filter fun j =>
      let n := ((a%(2*d)) + j) % (2 * d)
      Nat.Coprime ((n ^ 2 - n + 4) / 2) d).card := by
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp; omega),?_⟩
    have eq : (a%(2*d)+(n-a))%(2*d) = n%(2*d) := by rw [Nat.mod_add_mod]; congr 1; omega
    rw [eq]
    have gg := hl n hi hp
    change Nat.gcd _ _ = 1 at gg ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec, ← periodic n d hd, ← Nat.gcd_rec, Nat.gcd_comm]
    exact gg
  · intro i hi j hj he; have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    dsimp at he; omega

private theorem gt17 {n : ℕ} (hn : 7 ≤ n) : 17 < ((n ^ 2 - n + 4) / 2) := by
  have hsq : n ≤ n^2 := Nat.le_self_pow (by decide : 2≠0) n
  have h : 34+n ≤ n^2 := by nlinarith [Nat.mul_le_mul hn (by omega : 6 ≤ n-1),Nat.sub_add_cancel (by omega : 1≤n)]
  omega

private theorem good30 {n : ℕ} (hn : 7≤n) (hp : (((n ^ 2 - n + 4) / 2)).Prime) : (((n ^ 2 - n + 4) / 2)).Coprime 30 := by
  have hh := gt17 hn
  apply hp.coprime_iff_not_dvd.mpr
  intro h; change ((n ^ 2 - n + 4) / 2) ∣ 2*3*5 at h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  · have := Nat.le_of_dvd (by decide) h; omega

private theorem good510 {n : ℕ} (hn : 7≤n) (hp : (((n ^ 2 - n + 4) / 2)).Prime) : (((n ^ 2 - n + 4) / 2)).Coprime 510 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h; change ((n ^ 2 - n + 4) / 2) ∣ 30*17 at h
  rcases hp.dvd_mul.mp h with h|h
  · exact hp.coprime_iff_not_dvd.mp (good30 hn hp) h
  · have := Nat.le_of_dvd (by decide) h; have := gt17 hn; omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem checkSmall : ∀ a : Fin 7, 1≤a.val → ∀ L : Fin 50, 1≤L.val →
    C a.val (a.val+L.val-1) ≤ C 1 L.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem check48 : ∀ r : Fin 60, ∀ L : Fin 49, ((Finset.range L.val).filter fun j =>
      let n := (r.val + j) % (2 * 30)
      Nat.Coprime ((n ^ 2 - n + 4) / 2) 30).card ≤ C 1 L.val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem check49 : ∀ r : Fin 1020, ((Finset.range 49).filter fun j =>
      let n := (r.val + j) % (2 * 510)
      Nat.Coprime ((n ^ 2 - n + 4) / 2) 510).card ≤ 14 := by decide +kernel

theorem through_fortynine (a L : ℕ) (ha : 0<a) (hL : 0<L) (hu : L≤49) : C a (a+L-1) ≤ C 1 L := by
  by_cases hh : a<7
  · exact checkSmall ⟨a,hh⟩ ha ⟨L,by omega⟩ hL
  by_cases ht : L<49
  · exact (upper_bound (d:=30) (by decide) (fun n hn hp => good30 (by have := (Finset.mem_Icc.mp hn).1; omega) hp) hL).trans (check48 ⟨a%60,Nat.mod_lt _ (by decide)⟩ ⟨L,ht⟩)
  · have := show L=49 by omega
    subst L
    have hpre : C 1 49=14 := by decide +kernel
    rw [hpre]
    exact (upper_bound (d:=510) (by decide) (fun n hn hp => good510 (by have := (Finset.mem_Icc.mp hn).1; omega) hp) hL).trans (check49 ⟨a%1020,Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem check50 : ∀ r : Fin 1020, r.val ∉ ({306,366,606,666} : Finset ℕ) →
    ((Finset.range 50).filter fun j =>
      let n := (r.val + j) % (2 * 510)
      Nat.Coprime ((n ^ 2 - n + 4) / 2) 510).card ≤ 14 := by decide +kernel

/-- At the critical width, only four starting classes can overflow. -/
def H1 : Prop := ∀ a : ℕ, 7 ≤ a → a % 1020 ∈ ({306,366,606,666} : Finset ℕ) →
    C a (a+49) ≤ 14

/-- Control the windows strictly longer than the critical width. -/
def H2 : Prop := ∀ a L : ℕ, 1 ≤ a → 51 ≤ L → C a (a+L-1) ≤ C 1 L

theorem main : H1 → H2 → type_of% @OMA.S_mo_388795.main := by
  intro h₁ h₂ a b ha hab
  let L := b-a+1
  have hL : 0<L := by dsimp [L]; omega
  have hb : a+L-1=b := by dsimp [L]; omega
  change C a b ≤ C 1 L
  rw [← hb]
  by_cases hs : L≤49
  · exact through_fortynine a L ha hL hs
  by_cases hl : 51≤L
  · exact h₂ a L ha hl
  have he : L=50 := by omega
  rw [he,show C 1 50=14 by decide +kernel]
  change C a (a+49) ≤ 14
  by_cases hearly : a<7
  · have hc : ∀ k : Fin 7, 1≤k.val → C k.val (k.val+49) ≤ 14 := by decide +kernel
    exact hc ⟨a,hearly⟩ ha
  by_cases hr : a%1020 ∈ ({306,366,606,666} : Finset ℕ)
  · exact h₁ a (by omega) hr
  · exact (upper_bound (a:=a) (d:=510) (L:=50) (by decide)
      (fun n hn hp => good510 (by have := (Finset.mem_Icc.mp hn).1; omega) hp) (by decide)).trans
      (check50 ⟨a%1020,Nat.mod_lt _ (by decide)⟩ hr)

end OMA.R_mo_388795_R2
