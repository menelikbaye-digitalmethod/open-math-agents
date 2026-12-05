import OMAStatements.S_oeis_a269526
import Mathlib
/- Jones's A269526, in the zero-based A274528 convention. The general
periodicity argument specializes the forbidden-sequence theorem of Dress,
Flammenkamp and Pink, with later proofs by Landman and Askgaard. The final
column certificate disproves Conjecture 26 of Dekking, Shallit and Sloane,
Queens in Exile (2020). -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
section
namespace QueenMath
open OMA.S_oeis_a269526

private theorem mex_exists (s : Finset ℕ) : ∃ x : ℕ, x∉s := by
  refine ⟨s.sup id+1, ?_⟩
  intro h
  have hh : s.sup id+1 ≤ s.sup id := Finset.le_sup (f:=id) h
  omega

theorem mex_eq_iff (s : Finset ℕ) (x : ℕ) :
    mex s=x ↔ x∉s ∧ ∀ y<x,y∈s := by
  change sInf {n : ℕ | n∉s}=x ↔ _
  constructor
  · rintro rfl
    refine ⟨Nat.sInf_mem (mex_exists s), ?_⟩
    intro y hy
    by_contra hn
    exact (Nat.not_le_of_lt hy) (Nat.sInf_le (s:={n : ℕ | n∉s}) hn)
  · rintro ⟨hn,hl⟩
    apply Nat.le_antisymm (Nat.sInf_le (s:={n : ℕ | n∉s}) hn)
    apply Nat.le_of_not_gt
    exact fun hh => (Nat.sInf_mem (s:={n : ℕ | n∉s}) (mex_exists s)) (hl _ hh)

theorem law_T : Law T := by
  intro c r
  rw [T]
  congr 1
  congr 1
  · unfold used
    apply Finset.image_congr
    intro i hi
    simp [Finset.mem_range.mp hi]
  · unfold external
    apply Finset.biUnion_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]

end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

def shift (d : ℕ) (s : Finset ℕ) := s.image (·+d)
def pad (d : ℕ) (s : Finset ℕ) := Finset.range d ∪ shift d s

theorem external_shift_of (F : ℕ → ℕ → ℕ) (c r d : ℕ) (hr : c ≤ r)
    (hf : ∀ j<c, ∀ t ≥ r-(c-j), F j (t+d)=F j t+d) :
    external F c (r+d)=shift d (external F c r) := by
  classical
  ext x
  simp only [external,shift,Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,hx⟩
    have hle : c-j ≤ r := by omega
    have hle' : c-j ≤ r+d := by omega
    rw [if_pos hle'] at hx
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx
    have hh : ∀ t ≥ r-(c-j), F j (t+d)=F j t+d := hf j hj
    have ha : r+d+(c-j)=(r+(c-j))+d := by omega
    have hb : r+d-(c-j)=(r-(c-j))+d := by omega
    rw [ha,hb,hh r (by omega),hh (r+(c-j)) (by omega),hh _ le_rfl] at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
    · exact ⟨_,⟨j,hj,by simp [hle]⟩,hx.symm⟩
  · rintro ⟨y,⟨j,hj,hy⟩,rfl⟩
    refine ⟨j,hj,?_⟩
    have hle : c-j ≤ r := by omega
    have hle' : c-j ≤ r+d := by omega
    have hh : ∀ t ≥ r-(c-j), F j (t+d)=F j t+d := hf j hj
    rw [if_pos hle] at hy
    rw [if_pos hle',show r+d+(c-j)=(r+(c-j))+d by omega,
      show r+d-(c-j)=(r-(c-j))+d by omega,hh r (by omega),hh (r+(c-j)) (by omega),hh _ le_rfl]
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at *
    rcases hy with (rfl | rfl) | rfl <;> tauto

private lemma mex_pad (d : ℕ) (s : Finset ℕ) : mex (pad d s)=mex s+d := by
  have hs := (mex_eq_iff s (mex s)).mp rfl
  apply (mex_eq_iff _ _).mpr
  constructor
  · simp [pad,shift,hs.1]
  · intro x hx
    by_cases hxd : x<d
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hxd)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x-d,hs.2 _ (by omega),by omega⟩)

private lemma used_succ (F : ℕ → ℕ → ℕ) (c r : ℕ) :
    used F c (r+1)=insert (F c r) (used F c r) := by simp [used,Finset.range_add_one]

theorem propagate {F : ℕ → ℕ → ℕ} (h : Law F) (c R d : ℕ)
    (hu : used F c (R+d)=pad d (used F c R))
    (he : ∀ r ≥ R, external F c (r+d)=shift d (external F c r)) :
    ∀ r ≥ R, F c (r+d)=F c r+d := by
  have step (r : ℕ) (hr : R ≤ r) (hu' : used F c (r+d)=pad d (used F c r)) :
      F c (r+d)=F c r+d := by
    rw [h c (r+d),h c r,hu',he r hr,←mex_pad]
    congr 1
    simp [pad,shift,Finset.image_union,Finset.union_assoc]
  intro r hr
  apply step r hr
  induction r,hr using Nat.le_induction with
  | base => exact hu
  | succ r hr ih =>
    rw [show r+1+d=r+d+1 by omega,used_succ,used_succ,step r hr ih,ih]
    simp [pad,shift,Finset.union_insert]
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private lemma fresh {F} (h : Law F) (c r : ℕ) :
    F c r ∉ used F c r ∪ external F c r :=
  ((mex_eq_iff _ _).mp (h c r).symm).1

private lemma mex_le_of_free {F} (h : Law F) (c r x : ℕ)
    (hx : x ∉ used F c r ∪ external F c r) : F c r ≤ x := by
  by_contra! hn
  exact hx (((mex_eq_iff _ _).mp (h c r).symm).2 _ hn)

private lemma used_inj {F} (h : Law F) (c : ℕ) : Function.Injective (F c) := by
  intro i j hij
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact fresh h c j (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr hlt,hij⟩))
  · exact fresh h c i (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_range.mpr hgt,hij.symm⟩))

private lemma used_card {F} (h : Law F) (c r : ℕ) : (used F c r).card=r := by
  simp [used,Finset.card_image_of_injective _ (used_inj h c)]

private lemma ext_card (F : ℕ → ℕ → ℕ) (c r : ℕ) : (external F c r).card ≤ 3*c := by
  unfold external
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ Finset.range c, 3 := by
      apply Finset.sum_le_sum
      intro j hj
      apply (Finset.card_union_le _ _).trans
      have h2 : ({F j r,F j (r+(c-j))} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      split <;> simp <;> omega
    _ = _ := by simp [Nat.mul_comm]

private lemma upper {F} (h : Law F) (c r : ℕ) : F c r ≤ r+3*c := by
  have hs := (mex_eq_iff _ _).mp (h c r).symm
  have hh : Finset.range (F c r) ⊆ used F c r ∪ external F c r :=
    fun x hx => hs.2 x (Finset.mem_range.mp hx)
  have hz := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,used_card h] at hz
  have hce := ext_card F c r
  omega

private lemma extent {F} (h : Law F) (c r x : ℕ) (hx : x∈used F c r) : x<r+3*c := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have hi' := Finset.mem_range.mp hi
  have := upper h c i
  omega

private lemma missing {F} (h : Law F) (c B : ℕ)
    (he : ∀ t x, x ∈ external F c t → t ≤ x+B)
    (r x : ℕ) (hx : x∉used F c r) : r ≤ x+B+1+3*c := by
  have bound : used F c r ⊆ Finset.range (x+B+1+3*c) := by
    intro y hmem
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hmem
    have htr := Finset.mem_range.mp ht
    apply Finset.mem_range.mpr
    by_cases hsmall : t ≤ x+B
    · have := upper h c t; omega
    · have hfree : x ∉ used F c t ∪ external F c t := by
        intro hi
        rcases Finset.mem_union.mp hi with hu | hext
        · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hu
          exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans htr),heq⟩)
        · exact hsmall (he _ _ hext)
      have := mex_le_of_free h c t x hfree
      omega
  simpa only [used_card h,Finset.card_range] using Finset.card_le_card bound

private lemma earlier_bounds {F : ℕ → ℕ → ℕ} (c B : ℕ)
    (hf : ∀ j<c, ∀ t, t ≤ F j t+B) :
    ∀ r x, x∈external F c r → r ≤ x+(B+c) := by
  intro r x hx
  obtain ⟨j,hj,hjmem⟩ := Finset.mem_biUnion.mp hx
  have h := hf j (Finset.mem_range.mp hj)
  rcases Finset.mem_union.mp hjmem with hs | hs
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have := h r; omega
    · have := h (r+(c-j)); omega
  · split at hs
    · have hx := Finset.mem_singleton.mp hs
      have := h (r-(c-j)); omega
    · simp at hs
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private def mask (F : ℕ → ℕ → ℕ) (c K r : ℕ) (i : Fin (2*K+1)) : Bool :=
  decide ((r-K+i.val) ∈ used F c r)

private lemma mask_collision (F : ℕ → ℕ → ℕ) (c K R P : ℕ) :
    ∃ a b : ℕ, a<b ∧ mask F c K (R+P*a)=mask F c K (R+P*b) := by
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => mask F c K (R+P*n))
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,he⟩
  · exact ⟨b,a,h,he.symm⟩

private lemma masks_translate {F} (h : Law F) (c K r d : ℕ)
    (hr : K ≤ r) (hK : 3*c ≤ K)
    (full : ∀ t x, x+K<t → x∈used F c t)
    (hm : mask F c K r=mask F c K (r+d)) :
    used F c (r+d)=pad d (used F c r) := by
  ext x
  by_cases hxd : x<d
  · exact iff_of_true (full _ _ (by omega))
      (Finset.mem_union_left _ (Finset.mem_range.mpr hxd))
  · obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ x)
    have he : x=y+d := by omega
    rw [he]
    have hpad : y+d∈pad d (used F c r) ↔ y∈used F c r := by simp [pad,shift]
    rw [hpad]
    by_cases hlow : y+K<r
    · exact iff_of_true (full _ _ (by omega)) (full _ _ hlow)
    by_cases hhigh : r+3*c ≤ y
    · exact iff_of_false (fun hmem => by have := extent h c (r+d) _ hmem; omega)
        (fun hmem => by have := extent h c r _ hmem; omega)
    let i : Fin (2*K+1) := ⟨y-(r-K),by omega⟩
    have heq := congrFun hm i
    have h1 : r-K+i.val=y := by dsimp [i]; omega
    have h2 : r+d-K+i.val=y+d := by dsimp [i]; omega
    simpa only [mask,h1,h2,decide_eq_decide] using heq.symm

private lemma iterate_shift (f : ℕ → ℕ) (R P : ℕ) (h : ∀ r ≥ R,f (r+P)=f r+P)
    (m r : ℕ) (hr : R ≤ r) : f (r+P*m)=f r+P*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    omega

private def Coherent (F : ℕ → ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ R P B : ℕ, 0<P ∧ ∀ j<c,
    (∀ r ≥ R, F j (r+P)=F j r+P) ∧ (∀ r, r ≤ F j r+B)

private lemma coherent {F} (h : Law F) (c : ℕ) : Coherent F c := by
  induction c with
  | zero => exact ⟨0,1,0,by decide, by omega⟩
  | succ c ih =>
    obtain ⟨R,P,B,hP,hold⟩ := ih
    let K := (B+c)+1+3*c
    let start := R+c+K
    have he := earlier_bounds c B (fun j hj => (hold j hj).2)
    have hfull (t x : ℕ) (hl : x+K<t) : x∈used F c t := by
      by_contra hn
      have := missing h c _ he t x hn
      dsimp [K] at hl
      omega
    obtain ⟨a,b,hab,hm⟩ := mask_collision F c K start P
    let s := start+P*a
    let d := P*(b-a)
    have hd : 0<d := Nat.mul_pos hP (by omega)
    have hx : s+d=start+P*b := by
      dsimp [s,d]
      rw [Nat.add_assoc,←Nat.mul_add]; congr 2; omega
    have hm' : mask F c K s=mask F c K (s+d) := hx ▸ hm
    have hsK : K ≤ s := by dsimp [s,start]; omega
    have hsR : R+c ≤ s := by dsimp [s,start]; omega
    have hmask := masks_translate h c K s d hsK (by dsimp [K]; omega) hfull hm'
    have hext (r : ℕ) (hr : s≤r) : external F c (r+d)=shift d (external F c r) := by
      apply external_shift_of F c r d (by omega)
      intro j hj t ht
      exact iterate_shift _ R P (hold j hj).1 (b-a) t (by omega)
    have hcol := propagate h c s d hmask hext
    refine ⟨s,d,B+K,hd,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ c) with rfl | hjc
    · refine ⟨hcol,?_⟩
      intro r
      have hfr : F j r ∉ used F j r := fun hu => fresh h _ _ (Finset.mem_union_left _ hu)
      have hn := missing h j _ he r (F j r) hfr
      dsimp [K]
      omega
    · refine ⟨?_,?_⟩
      · intro r hr
        exact iterate_shift _ R P (hold j hjc).1 (b-a) r (by omega)
      · intro r
        have := (hold j hjc).2 r
        omega

theorem all_periodic {F} (h : Law F) (c : ℕ) : AddPeriodic (F c) := by
  obtain ⟨R,P,B,hP,he⟩ := coherent h (c+1)
  exact ⟨R,P,hP,(he c (by omega)).1⟩

end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

private lemma iterate_diff (f : ℕ → ℕ) (R : ℕ) (C : ℤ)
    (h : ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C) (m r : ℕ) (hr : R ≤ r) :
    (f (r+16*m):ℤ)=(f r:ℤ)+m*C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]
    push_cast; ring

theorem no_increment {f : ℕ → ℕ} (hp : AddPeriodic f)
    (hno : ¬∃ R : ℕ, ∀ r ≥ R,f (r+16)=f r+16) :
    ¬∃ (R : ℕ) (C : ℤ), ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C := by
  rintro ⟨R,C,h⟩
  obtain ⟨S,P,hP,hs⟩ := hp
  let r := max S R
  have h1 := iterate_diff f R C h P r (le_max_right _ _)
  have h2 : f (r+16*P)=f r+16*P := by
    simpa only [Nat.mul_comm P 16] using iterate_shift f S P hs 16 r (le_max_left _ _)
  rw [h2] at h1
  push_cast at h1
  have hP' : (P:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hP)
  have hC : C=16 := by
    have hz : (P:ℤ)*(C-16)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hP')
  subst C
  apply hno
  exact ⟨R,fun r hr => by exact_mod_cast h r hr⟩

/-- The prescribed denominator forces an eventually constant 16-step difference. -/
theorem no_denominator {f : ℕ → ℕ}
    (hno : ¬∃ (R : ℕ) (C : ℤ), ∀ r ≥ R,(f (r+16):ℤ)=(f r:ℤ)+C) :
    ¬∃ q : Polynomial ℚ, PowerSeries.mk (fun r => (f r:ℚ)) *
      (1-PowerSeries.X) * (1-PowerSeries.X^16) = (q:PowerSeries ℚ) := by
  rintro ⟨q,hq⟩
  let A := PowerSeries.mk fun r => (f r:ℚ)
  let B := A*(1-PowerSeries.X)
  change B*(1-PowerSeries.X^16) = _ at hq
  have cb (n : ℕ) : PowerSeries.coeff (n+1) B = (f (n+1):ℚ)-f n := by
    simp [B,A,mul_sub,PowerSeries.coeff_succ_mul_X]
  have step (n : ℕ) (hn : q.natDegree ≤ n) :
      (f (n+17):ℤ)-f (n+1)=(f (n+16):ℤ)-f n := by
    have he := congrArg (PowerSeries.coeff (n+1+16)) hq
    simp only [mul_sub,mul_one,map_sub,Polynomial.coeff_coe,PowerSeries.coeff_mul_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<n+1+16)] at he
    rw [show n+1+16=(n+16)+1 by omega,cb,cb] at he
    have hrat : (f (n+17):ℚ)-f (n+1)=(f (n+16):ℚ)-f n := by
      change (f (n+17):ℚ)-f (n+16)-((f (n+1):ℚ)-f n)=0 at he
      linarith
    exact_mod_cast hrat
  apply hno
  refine ⟨q.natDegree,(f (q.natDegree+16):ℤ)-f q.natDegree,?_⟩
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    rw [show n+1+16=n+17 by omega]
    have := step n hn
    omega
end QueenMath

namespace QueenMath
open OMA.S_oeis_a269526

theorem one_based_differences (k : ℕ) :
    ∃ R P : ℕ, 0<P ∧ ∀ n ≥ R, (A (n+P+1) k:ℤ)-A (n+P) k =
      (A (n+1) k:ℤ)-A n k := by
  obtain ⟨R,P,hP,h⟩ := all_periodic law_T (k-1)
  refine ⟨R+1,P,hP,?_⟩
  intro n hn
  have h1 := h n (by omega)
  have h2 := h (n-1) (by omega)
  unfold A
  rw [show n+P+1-1=n+P by omega,show n+P-1=(n-1)+P by omega,
    show n+1-1=n by omega,h1,h2]
  push_cast
  ring
end QueenMath

namespace QueenCertificate
-- Each byte is a proposed cell value, in order from the lowest byte.
def columnBytes : ℕ → ℕ
  | 0 => 0xe0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
  | 1 => 0xdddcdfded9d8dbdad5d4d7d6d1d0d3d2cdcccfcec9c8cbcac5c4c7c6c1c0c3c2bdbcbfbeb9b8bbbab5b4b7b6b1b0b3b2adacafaea9a8abaaa5a4a7a6a1a0a3a29d9c9f9e99989b9a95949796919093928d8c8f8e89888b8a85848786818083827d7c7f7e79787b7a75747776717073726d6c6f6e69686b6a65646766616063625d5c5f5e59585b5a55545756515053524d4c4f4e49484b4a45444746414043423d3c3f3e39383b3a35343736313033322d2c2f2e29282b2a25242726212023221d1c1f1e19181b1a15141716111013120d0c0f0e09080b0a0504070601000302
  | 2 => 0xe1d9dbdadddcd7d6d3d8d0d2d5d4cfced1c9cbcacdccc7c6c3c8c0c2c5c4bfbec1b9bbbabdbcb7b6b3b8b0b2b5b4afaeb1a9abaaadaca7a6a3a8a0a2a5a49f9ea1999b9a9d9c97969398909295948f8e91898b8a8d8c87868388808285847f7e81797b7a7d7c77767378707275746f6e71696b6a6d6c67666368606265645f5e61595b5a5d5c57565358505255544f4e51494b4a4d4c47464348404245443f3e41393b3a3d3c37363338303235342f2e31292b2a2d2c27262328202225241f1e21191b1a1d1c17161318101215140f0e11090b0a0d0c070603080002050401
  | 3 => 0xdcddd7dbdad9d8d5d6d3d4ced2d1d0cfcccdc7cbcac9c8c5c6c3c4bec2c1c0bfbcbdb7bbbab9b8b5b6b3b4aeb2b1b0afacada7abaaa9a8a5a6a3a49ea2a1a09f9c9d979b9a9998959693948e9291908f8c8d878b8a8988858683847e8281807f7c7d777b7a7978757673746e7271706f6c6d676b6a6968656663645e6261605f5c5d575b5a5958555653544e5251504f4c4d474b4a4948454643443e4241403f3c3d373b3a3938353633342e3231302f2c2d272b2a2928252623241e2221201f1c1d171b1a1918151613140e1211100f0c0d070b0a090802060304010005
  | 4 => 0xdfd8dcd3d6dad9d4d7d5d1d0ced2cdcbcfc8ccc3c6cac9c4c7c5c1c0bec2bdbbbfb8bcb3b6bab9b4b7b5b1b0aeb2adabafa8aca3a6aaa9a4a7a5a1a09ea29d9b9f989c93969a9994979591908e928d8b8f888c83868a8984878581807e827d7b7f787c73767a7974777571706e726d6b6f686c63666a6964676561605e625d5b5f585c53565a5954575551504e524d4b4f484c43464a4944474541403e423d3b3f383c33363a3934373531302e322d2b2f282c23262a2924272521201e221d1b1f181c13161a1914171511100e0c0d0b1206090f020a05040100080703
  | 5 => 0xe2dedddfd4d7dcd1d0cbc9d3c8d5cac6d2cecdcfc4c7ccc1c0bbb9c3b8c5bab6c2bebdbfb4b7bcb1b0aba9b3a8b5aaa6b2aeadafa4a7aca1a09b99a398a59a96a29e9d9f94979c91908b899388958a86928e8d8f84878c81807b798378857a76827e7d7f74777c71706b697368756a66726e6d6f64676c61605b596358655a56625e5d5f54575c51504b495348554a46524e4d4f44474c41403b394338453a36423e3d3f34373c31302f2b3328352a29322e2d2423272c212026191d18251a16221e151f1b171c110c0f0b1413120a10080e0100030d090507060204
  | 6 => 0xe3d2e0d9d1ddcbcfd4cad5c7d6cec8ccd3c2d0c9c1cdbbbfc4bac5b7c6beb8bcc3b2c0b9b1bdabafb4aab5a7b6aea8acb3a2b0a9a1ad9b9fa49aa597a69e989ca392a099919d8b8f948a9587968e888c93829089818d7b7f847a8577867e787c83728079717d6b6f746a7567766e686c73627069616d5b5f645a6557665e585c63546059525d4b4f4a485551564e444c53425049414d3b3f3a3845374746343c433240392f3e3d2b2a2835313626242c33273029222e2d1f1b1a2521161e181c231220190f131d0b140a1517060e110100100d0c07030208040509
  | 7 => 0xd8d5e1cbd3d2ddd7cfd6ccc9d0cacec4c8c5d1bbc3c2cdc7bfc6bcb9c0babeb4b8b5c1abb3b2bdb7afb6aca9b0aaaea4a8a5b19ba3a2ada79fa69c99a09a9e949895a18b93929d978f968c89908a8e848885917b83828d877f867c79807a7e747875816b73727d776f766c69706a6e646865715b63626d675f665c59605a5e525855614b534a5d574f564c5450484e494745513b43424d3d3f463c44403a3e39373541383332362d2f2c2634302a2e22242531202b1b1d271f292823131a21171415111c10121e0d1916180901000c07040502080f0e06030b0a
  | 8 => 0xcedbd8e0d5d6d3ccdad9c4d1c2cdc7bfbecbc8d0c5c6c3bccac9b4c1b2bdb7afaebbb8c0b5b6b3acbab9a4b1a2ada79f9eaba8b0a5a6a39caaa994a1929d978f8e9b98a09596938c9a998491828d877f7e8b88908586777c8a897481727d75836f7b78806a76676c7a796471626d65735f6b68705a6e665c69616358595d57604f5b4a52555e564c54495347424d513f3e4b4850454e463c44394338323d412f313b3a40352c332e34362927372d25301f2b28221a26231e1c2a1b171911241d12211820151016070903000205041413060b0a01080f0e0d0c
  | 9 => 0xccdacbc8d8ded5cdc9c2d2c1d7cfc6d3d4cabbbcc7cec5bdb9c0b1b0c3bfb6adc4baabacb8beb5a4a9a8b2a1b7afa6b3b4aa9b9ca7aea59d99a0a291a39f96908c9a8b88989e958d8982928197867b93948a7a7c878f8e7d79807170837f856d846a6b6c787e756469687277737666746e5a5b5c676f655d596062615f5651635e494d4c585455444b505257534f46404e4a3d3a474345343b374831353f36303e41423c2e262924392b3238332f212d1b2a232c271c252819202214151f1e0d131a0a18171d0304020b12011606080c0e11000905100f07
  | _ => 0
def V (c r : ℕ) := (columnBytes c >>> (8*r)) % 256
def start : ℕ → ℕ
  | 0 => 64
  | 1 => 65
  | 2 => 66
  | 3 => 67
  | 4 => 68
  | 5 => 69
  | 6 => 90
  | 7 => 91
  | 8 => 131
  | 9 => 139
  | _ => 0
end QueenCertificate

namespace QueenCertificate
open OMA.S_oeis_a269526
open Finset

def mask : List ℕ → ℕ
  | [] => 0
  | a::l => 2^a ||| mask l

private theorem mask_mem (l : List ℕ) (y : ℕ) :
    (mask l).testBit y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]; tauto

def neighbors (c r : ℕ) : List ℕ :=
  (List.range c).flatMap fun j => [V j r, V j (r+(c-j))] ++
    (if c-j≤r then [V j (r-(c-j))] else [])

private theorem mem_neighbors (c r y : ℕ) : y∈neighbors c r ↔ y∈external V c r := by
  simp only [neighbors, external, List.mem_flatMap, List.mem_range, Finset.mem_biUnion,
    Finset.mem_range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  apply exists_congr
  intro j
  split_ifs <;> simp

def umask (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => umask c r ||| 2^(V c r)

theorem bit_used (c r y : ℕ) : (umask c r).testBit y=true ↔ y∈used V c r := by
  induction r with
  | zero => simp [umask, used]
  | succ r ih =>
    simp only [umask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [used, range_add_one, image_insert, mem_insert]; tauto

def testCell (c r : ℕ) : Bool :=
  let x := V c r
  let s := umask c r ||| mask (neighbors c r)
  !s.testBit x && ((s &&& (2^x-1)) == (2^x-1))

theorem cell_ok (c r : ℕ) (h : testCell c r = true) :
    V c r = mex (used V c r ∪ external V c r) := by
  let s := umask c r ||| mask (neighbors c r)
  let x := V c r
  have hc : (!s.testBit x && ((s &&& (2^x-1)) == (2^x-1))) = true := h
  obtain ⟨no,low⟩ := Bool.and_eq_true_iff.mp hc
  have hl : (s &&& (2^x-1)) = 2^x-1 := eq_of_beq low
  have bits (y : ℕ) : s.testBit y = true ↔ y∈used V c r ∪ external V c r := by
    simp [s, bit_used, mask_mem, mem_neighbors]
  symm
  apply (QueenMath.mex_eq_iff _ _).2
  constructor
  · intro hx
    have := (bits x).2 hx
    simp [this] at no
  · intro y hy
    apply (bits _).1
    have e := congrArg (fun z : ℕ => z.testBit y) hl
    exact (by simpa using e : y<x → s.testBit y=true) hy

theorem agreement {F : ℕ → ℕ → ℕ} (hf : Law F) (c r : ℕ)
    (h : ∀ a<10, ∀ b<225-a, testCell a b=true) (hc : c<10) (hr : r<225-c) :
    F c r = V c r := by
  rw [hf, cell_ok c r (h c hc r hr)]
  congr 1
  congr 1
  · unfold used
    apply image_congr
    intro i hi
    exact agreement hf c i h hc (by have := mem_range.mp hi; omega)
  · unfold external
    apply biUnion_congr rfl
    intro j hj
    have hlt := mem_range.mp hj
    have lower (t : ℕ) (ht : t ≤ r+(c-j)) : F j t=V j t :=
      agreement hf j t h (by omega) (by omega)
    simp only [lower r (by omega), lower _ le_rfl, lower (r-(c-j)) (by omega)]
termination_by (c,r)
decreasing_by all_goals first | exact Prod.Lex.left _ _ hlt | apply Prod.Lex.right; simpa using hi

end QueenCertificate

namespace QueenCertificate

-- The input is a witness. A block replays only the indicated moves.
def checkRun (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, u =>
    let x := V c r
    let s := u ||| mask (neighbors c r)
    (!s.testBit x && ((s &&& (2^x-1)) == (2^x-1))) &&
      checkRun c len (r+1) (u ||| 2^x)

private theorem run_sound (c len r : ℕ) (h : checkRun c len r (umask c r)=true) :
    ∀ i : ℕ, (r ≤ i) → (i < r+len) → testCell c i=true := by
  induction len generalizing r with
  | zero => omega
  | succ len ih =>
    obtain ⟨h0,hs⟩ := Bool.and_eq_true_iff.mp h
    intro i lo hi
    by_cases he : i=r
    · subst i; exact h0
    · exact ih (r+1) hs i (by omega) (by omega)
private theorem m0_0 : umask 0 0 = 0 := rfl
private theorem b0_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 0 i=true := by
  apply run_sound 0 16 0
  rw [m0_0]
  decide +kernel
private theorem m0_16 : umask 0 16 = 0xffff := by
  change ((((((((((((((((umask 0 0 ||| 2^(V 0 0)) ||| 2^(V 0 1)) ||| 2^(V 0 2)) ||| 2^(V 0 3)) ||| 2^(V 0 4)) ||| 2^(V 0 5)) ||| 2^(V 0 6)) ||| 2^(V 0 7)) ||| 2^(V 0 8)) ||| 2^(V 0 9)) ||| 2^(V 0 10)) ||| 2^(V 0 11)) ||| 2^(V 0 12)) ||| 2^(V 0 13)) ||| 2^(V 0 14)) ||| 2^(V 0 15)) = _
  rw [m0_0]
  decide +kernel
private theorem b0_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 0 i=true := by
  apply run_sound 0 16 16
  rw [m0_16]
  decide +kernel
private theorem m0_32 : umask 0 32 = 0xffffffff := by
  change ((((((((((((((((umask 0 16 ||| 2^(V 0 16)) ||| 2^(V 0 17)) ||| 2^(V 0 18)) ||| 2^(V 0 19)) ||| 2^(V 0 20)) ||| 2^(V 0 21)) ||| 2^(V 0 22)) ||| 2^(V 0 23)) ||| 2^(V 0 24)) ||| 2^(V 0 25)) ||| 2^(V 0 26)) ||| 2^(V 0 27)) ||| 2^(V 0 28)) ||| 2^(V 0 29)) ||| 2^(V 0 30)) ||| 2^(V 0 31)) = _
  rw [m0_16]
  decide +kernel
private theorem b0_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 0 i=true := by
  apply run_sound 0 16 32
  rw [m0_32]
  decide +kernel
private theorem m0_48 : umask 0 48 = 0xffffffffffff := by
  change ((((((((((((((((umask 0 32 ||| 2^(V 0 32)) ||| 2^(V 0 33)) ||| 2^(V 0 34)) ||| 2^(V 0 35)) ||| 2^(V 0 36)) ||| 2^(V 0 37)) ||| 2^(V 0 38)) ||| 2^(V 0 39)) ||| 2^(V 0 40)) ||| 2^(V 0 41)) ||| 2^(V 0 42)) ||| 2^(V 0 43)) ||| 2^(V 0 44)) ||| 2^(V 0 45)) ||| 2^(V 0 46)) ||| 2^(V 0 47)) = _
  rw [m0_32]
  decide +kernel
private theorem b0_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 0 i=true := by
  apply run_sound 0 16 48
  rw [m0_48]
  decide +kernel
private theorem m0_64 : umask 0 64 = 0xffffffffffffffff := by
  change ((((((((((((((((umask 0 48 ||| 2^(V 0 48)) ||| 2^(V 0 49)) ||| 2^(V 0 50)) ||| 2^(V 0 51)) ||| 2^(V 0 52)) ||| 2^(V 0 53)) ||| 2^(V 0 54)) ||| 2^(V 0 55)) ||| 2^(V 0 56)) ||| 2^(V 0 57)) ||| 2^(V 0 58)) ||| 2^(V 0 59)) ||| 2^(V 0 60)) ||| 2^(V 0 61)) ||| 2^(V 0 62)) ||| 2^(V 0 63)) = _
  rw [m0_48]
  decide +kernel
private theorem b0_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 0 i=true := by
  apply run_sound 0 16 64
  rw [m0_64]
  decide +kernel
private theorem m0_80 : umask 0 80 = 0xffffffffffffffffffff := by
  change ((((((((((((((((umask 0 64 ||| 2^(V 0 64)) ||| 2^(V 0 65)) ||| 2^(V 0 66)) ||| 2^(V 0 67)) ||| 2^(V 0 68)) ||| 2^(V 0 69)) ||| 2^(V 0 70)) ||| 2^(V 0 71)) ||| 2^(V 0 72)) ||| 2^(V 0 73)) ||| 2^(V 0 74)) ||| 2^(V 0 75)) ||| 2^(V 0 76)) ||| 2^(V 0 77)) ||| 2^(V 0 78)) ||| 2^(V 0 79)) = _
  rw [m0_64]
  decide +kernel
private theorem b0_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 0 i=true := by
  apply run_sound 0 16 80
  rw [m0_80]
  decide +kernel
private theorem m0_96 : umask 0 96 = 0xffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 80 ||| 2^(V 0 80)) ||| 2^(V 0 81)) ||| 2^(V 0 82)) ||| 2^(V 0 83)) ||| 2^(V 0 84)) ||| 2^(V 0 85)) ||| 2^(V 0 86)) ||| 2^(V 0 87)) ||| 2^(V 0 88)) ||| 2^(V 0 89)) ||| 2^(V 0 90)) ||| 2^(V 0 91)) ||| 2^(V 0 92)) ||| 2^(V 0 93)) ||| 2^(V 0 94)) ||| 2^(V 0 95)) = _
  rw [m0_80]
  decide +kernel
private theorem b0_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 0 i=true := by
  apply run_sound 0 16 96
  rw [m0_96]
  decide +kernel
private theorem m0_112 : umask 0 112 = 0xffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 96 ||| 2^(V 0 96)) ||| 2^(V 0 97)) ||| 2^(V 0 98)) ||| 2^(V 0 99)) ||| 2^(V 0 100)) ||| 2^(V 0 101)) ||| 2^(V 0 102)) ||| 2^(V 0 103)) ||| 2^(V 0 104)) ||| 2^(V 0 105)) ||| 2^(V 0 106)) ||| 2^(V 0 107)) ||| 2^(V 0 108)) ||| 2^(V 0 109)) ||| 2^(V 0 110)) ||| 2^(V 0 111)) = _
  rw [m0_96]
  decide +kernel
private theorem b0_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 0 i=true := by
  apply run_sound 0 16 112
  rw [m0_112]
  decide +kernel
private theorem m0_128 : umask 0 128 = 0xffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 112 ||| 2^(V 0 112)) ||| 2^(V 0 113)) ||| 2^(V 0 114)) ||| 2^(V 0 115)) ||| 2^(V 0 116)) ||| 2^(V 0 117)) ||| 2^(V 0 118)) ||| 2^(V 0 119)) ||| 2^(V 0 120)) ||| 2^(V 0 121)) ||| 2^(V 0 122)) ||| 2^(V 0 123)) ||| 2^(V 0 124)) ||| 2^(V 0 125)) ||| 2^(V 0 126)) ||| 2^(V 0 127)) = _
  rw [m0_112]
  decide +kernel
private theorem b0_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 0 i=true := by
  apply run_sound 0 16 128
  rw [m0_128]
  decide +kernel
private theorem m0_144 : umask 0 144 = 0xffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 128 ||| 2^(V 0 128)) ||| 2^(V 0 129)) ||| 2^(V 0 130)) ||| 2^(V 0 131)) ||| 2^(V 0 132)) ||| 2^(V 0 133)) ||| 2^(V 0 134)) ||| 2^(V 0 135)) ||| 2^(V 0 136)) ||| 2^(V 0 137)) ||| 2^(V 0 138)) ||| 2^(V 0 139)) ||| 2^(V 0 140)) ||| 2^(V 0 141)) ||| 2^(V 0 142)) ||| 2^(V 0 143)) = _
  rw [m0_128]
  decide +kernel
private theorem b0_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 0 i=true := by
  apply run_sound 0 16 144
  rw [m0_144]
  decide +kernel
private theorem m0_160 : umask 0 160 = 0xffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 144 ||| 2^(V 0 144)) ||| 2^(V 0 145)) ||| 2^(V 0 146)) ||| 2^(V 0 147)) ||| 2^(V 0 148)) ||| 2^(V 0 149)) ||| 2^(V 0 150)) ||| 2^(V 0 151)) ||| 2^(V 0 152)) ||| 2^(V 0 153)) ||| 2^(V 0 154)) ||| 2^(V 0 155)) ||| 2^(V 0 156)) ||| 2^(V 0 157)) ||| 2^(V 0 158)) ||| 2^(V 0 159)) = _
  rw [m0_144]
  decide +kernel
private theorem b0_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 0 i=true := by
  apply run_sound 0 16 160
  rw [m0_160]
  decide +kernel
private theorem m0_176 : umask 0 176 = 0xffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 160 ||| 2^(V 0 160)) ||| 2^(V 0 161)) ||| 2^(V 0 162)) ||| 2^(V 0 163)) ||| 2^(V 0 164)) ||| 2^(V 0 165)) ||| 2^(V 0 166)) ||| 2^(V 0 167)) ||| 2^(V 0 168)) ||| 2^(V 0 169)) ||| 2^(V 0 170)) ||| 2^(V 0 171)) ||| 2^(V 0 172)) ||| 2^(V 0 173)) ||| 2^(V 0 174)) ||| 2^(V 0 175)) = _
  rw [m0_160]
  decide +kernel
private theorem b0_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 0 i=true := by
  apply run_sound 0 16 176
  rw [m0_176]
  decide +kernel
private theorem m0_192 : umask 0 192 = 0xffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 176 ||| 2^(V 0 176)) ||| 2^(V 0 177)) ||| 2^(V 0 178)) ||| 2^(V 0 179)) ||| 2^(V 0 180)) ||| 2^(V 0 181)) ||| 2^(V 0 182)) ||| 2^(V 0 183)) ||| 2^(V 0 184)) ||| 2^(V 0 185)) ||| 2^(V 0 186)) ||| 2^(V 0 187)) ||| 2^(V 0 188)) ||| 2^(V 0 189)) ||| 2^(V 0 190)) ||| 2^(V 0 191)) = _
  rw [m0_176]
  decide +kernel
private theorem b0_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 0 i=true := by
  apply run_sound 0 16 192
  rw [m0_192]
  decide +kernel
private theorem m0_208 : umask 0 208 = 0xffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 192 ||| 2^(V 0 192)) ||| 2^(V 0 193)) ||| 2^(V 0 194)) ||| 2^(V 0 195)) ||| 2^(V 0 196)) ||| 2^(V 0 197)) ||| 2^(V 0 198)) ||| 2^(V 0 199)) ||| 2^(V 0 200)) ||| 2^(V 0 201)) ||| 2^(V 0 202)) ||| 2^(V 0 203)) ||| 2^(V 0 204)) ||| 2^(V 0 205)) ||| 2^(V 0 206)) ||| 2^(V 0 207)) = _
  rw [m0_192]
  decide +kernel
private theorem b0_208 : ∀ i : ℕ, (208 ≤ i) → (i < 224) → testCell 0 i=true := by
  apply run_sound 0 16 208
  rw [m0_208]
  decide +kernel
private theorem m0_224 : umask 0 224 = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 0 208 ||| 2^(V 0 208)) ||| 2^(V 0 209)) ||| 2^(V 0 210)) ||| 2^(V 0 211)) ||| 2^(V 0 212)) ||| 2^(V 0 213)) ||| 2^(V 0 214)) ||| 2^(V 0 215)) ||| 2^(V 0 216)) ||| 2^(V 0 217)) ||| 2^(V 0 218)) ||| 2^(V 0 219)) ||| 2^(V 0 220)) ||| 2^(V 0 221)) ||| 2^(V 0 222)) ||| 2^(V 0 223)) = _
  rw [m0_208]
  decide +kernel
private theorem b0_224 : ∀ i : ℕ, (224 ≤ i) → (i < 225) → testCell 0 i=true := by
  apply run_sound 0 1 224
  rw [m0_224]
  decide +kernel
private theorem c0 (i : ℕ) (hi : i<225) : testCell 0 i=true := by
  by_cases h0 : i<16
  · exact b0_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b0_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b0_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b0_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b0_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b0_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b0_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b0_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b0_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b0_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b0_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b0_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b0_192 i (by omega) h192
  by_cases h208 : i<224
  · exact b0_208 i (by omega) h208
  exact b0_224 i (by omega) hi
private theorem m1_0 : umask 1 0 = 0 := rfl
private theorem b1_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 1 i=true := by
  apply run_sound 1 16 0
  rw [m1_0]
  decide +kernel
private theorem m1_16 : umask 1 16 = 0xffff := by
  change ((((((((((((((((umask 1 0 ||| 2^(V 1 0)) ||| 2^(V 1 1)) ||| 2^(V 1 2)) ||| 2^(V 1 3)) ||| 2^(V 1 4)) ||| 2^(V 1 5)) ||| 2^(V 1 6)) ||| 2^(V 1 7)) ||| 2^(V 1 8)) ||| 2^(V 1 9)) ||| 2^(V 1 10)) ||| 2^(V 1 11)) ||| 2^(V 1 12)) ||| 2^(V 1 13)) ||| 2^(V 1 14)) ||| 2^(V 1 15)) = _
  rw [m1_0]
  decide +kernel
private theorem b1_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 1 i=true := by
  apply run_sound 1 16 16
  rw [m1_16]
  decide +kernel
private theorem m1_32 : umask 1 32 = 0xffffffff := by
  change ((((((((((((((((umask 1 16 ||| 2^(V 1 16)) ||| 2^(V 1 17)) ||| 2^(V 1 18)) ||| 2^(V 1 19)) ||| 2^(V 1 20)) ||| 2^(V 1 21)) ||| 2^(V 1 22)) ||| 2^(V 1 23)) ||| 2^(V 1 24)) ||| 2^(V 1 25)) ||| 2^(V 1 26)) ||| 2^(V 1 27)) ||| 2^(V 1 28)) ||| 2^(V 1 29)) ||| 2^(V 1 30)) ||| 2^(V 1 31)) = _
  rw [m1_16]
  decide +kernel
private theorem b1_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 1 i=true := by
  apply run_sound 1 16 32
  rw [m1_32]
  decide +kernel
private theorem m1_48 : umask 1 48 = 0xffffffffffff := by
  change ((((((((((((((((umask 1 32 ||| 2^(V 1 32)) ||| 2^(V 1 33)) ||| 2^(V 1 34)) ||| 2^(V 1 35)) ||| 2^(V 1 36)) ||| 2^(V 1 37)) ||| 2^(V 1 38)) ||| 2^(V 1 39)) ||| 2^(V 1 40)) ||| 2^(V 1 41)) ||| 2^(V 1 42)) ||| 2^(V 1 43)) ||| 2^(V 1 44)) ||| 2^(V 1 45)) ||| 2^(V 1 46)) ||| 2^(V 1 47)) = _
  rw [m1_32]
  decide +kernel
private theorem b1_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 1 i=true := by
  apply run_sound 1 16 48
  rw [m1_48]
  decide +kernel
private theorem m1_64 : umask 1 64 = 0xffffffffffffffff := by
  change ((((((((((((((((umask 1 48 ||| 2^(V 1 48)) ||| 2^(V 1 49)) ||| 2^(V 1 50)) ||| 2^(V 1 51)) ||| 2^(V 1 52)) ||| 2^(V 1 53)) ||| 2^(V 1 54)) ||| 2^(V 1 55)) ||| 2^(V 1 56)) ||| 2^(V 1 57)) ||| 2^(V 1 58)) ||| 2^(V 1 59)) ||| 2^(V 1 60)) ||| 2^(V 1 61)) ||| 2^(V 1 62)) ||| 2^(V 1 63)) = _
  rw [m1_48]
  decide +kernel
private theorem b1_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 1 i=true := by
  apply run_sound 1 16 64
  rw [m1_64]
  decide +kernel
private theorem m1_80 : umask 1 80 = 0xffffffffffffffffffff := by
  change ((((((((((((((((umask 1 64 ||| 2^(V 1 64)) ||| 2^(V 1 65)) ||| 2^(V 1 66)) ||| 2^(V 1 67)) ||| 2^(V 1 68)) ||| 2^(V 1 69)) ||| 2^(V 1 70)) ||| 2^(V 1 71)) ||| 2^(V 1 72)) ||| 2^(V 1 73)) ||| 2^(V 1 74)) ||| 2^(V 1 75)) ||| 2^(V 1 76)) ||| 2^(V 1 77)) ||| 2^(V 1 78)) ||| 2^(V 1 79)) = _
  rw [m1_64]
  decide +kernel
private theorem b1_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 1 i=true := by
  apply run_sound 1 16 80
  rw [m1_80]
  decide +kernel
private theorem m1_96 : umask 1 96 = 0xffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 80 ||| 2^(V 1 80)) ||| 2^(V 1 81)) ||| 2^(V 1 82)) ||| 2^(V 1 83)) ||| 2^(V 1 84)) ||| 2^(V 1 85)) ||| 2^(V 1 86)) ||| 2^(V 1 87)) ||| 2^(V 1 88)) ||| 2^(V 1 89)) ||| 2^(V 1 90)) ||| 2^(V 1 91)) ||| 2^(V 1 92)) ||| 2^(V 1 93)) ||| 2^(V 1 94)) ||| 2^(V 1 95)) = _
  rw [m1_80]
  decide +kernel
private theorem b1_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 1 i=true := by
  apply run_sound 1 16 96
  rw [m1_96]
  decide +kernel
private theorem m1_112 : umask 1 112 = 0xffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 96 ||| 2^(V 1 96)) ||| 2^(V 1 97)) ||| 2^(V 1 98)) ||| 2^(V 1 99)) ||| 2^(V 1 100)) ||| 2^(V 1 101)) ||| 2^(V 1 102)) ||| 2^(V 1 103)) ||| 2^(V 1 104)) ||| 2^(V 1 105)) ||| 2^(V 1 106)) ||| 2^(V 1 107)) ||| 2^(V 1 108)) ||| 2^(V 1 109)) ||| 2^(V 1 110)) ||| 2^(V 1 111)) = _
  rw [m1_96]
  decide +kernel
private theorem b1_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 1 i=true := by
  apply run_sound 1 16 112
  rw [m1_112]
  decide +kernel
private theorem m1_128 : umask 1 128 = 0xffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 112 ||| 2^(V 1 112)) ||| 2^(V 1 113)) ||| 2^(V 1 114)) ||| 2^(V 1 115)) ||| 2^(V 1 116)) ||| 2^(V 1 117)) ||| 2^(V 1 118)) ||| 2^(V 1 119)) ||| 2^(V 1 120)) ||| 2^(V 1 121)) ||| 2^(V 1 122)) ||| 2^(V 1 123)) ||| 2^(V 1 124)) ||| 2^(V 1 125)) ||| 2^(V 1 126)) ||| 2^(V 1 127)) = _
  rw [m1_112]
  decide +kernel
private theorem b1_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 1 i=true := by
  apply run_sound 1 16 128
  rw [m1_128]
  decide +kernel
private theorem m1_144 : umask 1 144 = 0xffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 128 ||| 2^(V 1 128)) ||| 2^(V 1 129)) ||| 2^(V 1 130)) ||| 2^(V 1 131)) ||| 2^(V 1 132)) ||| 2^(V 1 133)) ||| 2^(V 1 134)) ||| 2^(V 1 135)) ||| 2^(V 1 136)) ||| 2^(V 1 137)) ||| 2^(V 1 138)) ||| 2^(V 1 139)) ||| 2^(V 1 140)) ||| 2^(V 1 141)) ||| 2^(V 1 142)) ||| 2^(V 1 143)) = _
  rw [m1_128]
  decide +kernel
private theorem b1_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 1 i=true := by
  apply run_sound 1 16 144
  rw [m1_144]
  decide +kernel
private theorem m1_160 : umask 1 160 = 0xffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 144 ||| 2^(V 1 144)) ||| 2^(V 1 145)) ||| 2^(V 1 146)) ||| 2^(V 1 147)) ||| 2^(V 1 148)) ||| 2^(V 1 149)) ||| 2^(V 1 150)) ||| 2^(V 1 151)) ||| 2^(V 1 152)) ||| 2^(V 1 153)) ||| 2^(V 1 154)) ||| 2^(V 1 155)) ||| 2^(V 1 156)) ||| 2^(V 1 157)) ||| 2^(V 1 158)) ||| 2^(V 1 159)) = _
  rw [m1_144]
  decide +kernel
private theorem b1_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 1 i=true := by
  apply run_sound 1 16 160
  rw [m1_160]
  decide +kernel
private theorem m1_176 : umask 1 176 = 0xffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 160 ||| 2^(V 1 160)) ||| 2^(V 1 161)) ||| 2^(V 1 162)) ||| 2^(V 1 163)) ||| 2^(V 1 164)) ||| 2^(V 1 165)) ||| 2^(V 1 166)) ||| 2^(V 1 167)) ||| 2^(V 1 168)) ||| 2^(V 1 169)) ||| 2^(V 1 170)) ||| 2^(V 1 171)) ||| 2^(V 1 172)) ||| 2^(V 1 173)) ||| 2^(V 1 174)) ||| 2^(V 1 175)) = _
  rw [m1_160]
  decide +kernel
private theorem b1_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 1 i=true := by
  apply run_sound 1 16 176
  rw [m1_176]
  decide +kernel
private theorem m1_192 : umask 1 192 = 0xffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 176 ||| 2^(V 1 176)) ||| 2^(V 1 177)) ||| 2^(V 1 178)) ||| 2^(V 1 179)) ||| 2^(V 1 180)) ||| 2^(V 1 181)) ||| 2^(V 1 182)) ||| 2^(V 1 183)) ||| 2^(V 1 184)) ||| 2^(V 1 185)) ||| 2^(V 1 186)) ||| 2^(V 1 187)) ||| 2^(V 1 188)) ||| 2^(V 1 189)) ||| 2^(V 1 190)) ||| 2^(V 1 191)) = _
  rw [m1_176]
  decide +kernel
private theorem b1_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 1 i=true := by
  apply run_sound 1 16 192
  rw [m1_192]
  decide +kernel
private theorem m1_208 : umask 1 208 = 0xffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 1 192 ||| 2^(V 1 192)) ||| 2^(V 1 193)) ||| 2^(V 1 194)) ||| 2^(V 1 195)) ||| 2^(V 1 196)) ||| 2^(V 1 197)) ||| 2^(V 1 198)) ||| 2^(V 1 199)) ||| 2^(V 1 200)) ||| 2^(V 1 201)) ||| 2^(V 1 202)) ||| 2^(V 1 203)) ||| 2^(V 1 204)) ||| 2^(V 1 205)) ||| 2^(V 1 206)) ||| 2^(V 1 207)) = _
  rw [m1_192]
  decide +kernel
private theorem b1_208 : ∀ i : ℕ, (208 ≤ i) → (i < 224) → testCell 1 i=true := by
  apply run_sound 1 16 208
  rw [m1_208]
  decide +kernel
private theorem c1 (i : ℕ) (hi : i<224) : testCell 1 i=true := by
  by_cases h0 : i<16
  · exact b1_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b1_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b1_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b1_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b1_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b1_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b1_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b1_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b1_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b1_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b1_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b1_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b1_192 i (by omega) h192
  exact b1_208 i (by omega) hi
private theorem m2_0 : umask 2 0 = 0 := rfl
private theorem b2_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 2 i=true := by
  apply run_sound 2 16 0
  rw [m2_0]
  decide +kernel
private theorem m2_16 : umask 2 16 = 0x27fff := by
  change ((((((((((((((((umask 2 0 ||| 2^(V 2 0)) ||| 2^(V 2 1)) ||| 2^(V 2 2)) ||| 2^(V 2 3)) ||| 2^(V 2 4)) ||| 2^(V 2 5)) ||| 2^(V 2 6)) ||| 2^(V 2 7)) ||| 2^(V 2 8)) ||| 2^(V 2 9)) ||| 2^(V 2 10)) ||| 2^(V 2 11)) ||| 2^(V 2 12)) ||| 2^(V 2 13)) ||| 2^(V 2 14)) ||| 2^(V 2 15)) = _
  rw [m2_0]
  decide +kernel
private theorem b2_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 2 i=true := by
  apply run_sound 2 16 16
  rw [m2_16]
  decide +kernel
private theorem m2_32 : umask 2 32 = 0x27fffffff := by
  change ((((((((((((((((umask 2 16 ||| 2^(V 2 16)) ||| 2^(V 2 17)) ||| 2^(V 2 18)) ||| 2^(V 2 19)) ||| 2^(V 2 20)) ||| 2^(V 2 21)) ||| 2^(V 2 22)) ||| 2^(V 2 23)) ||| 2^(V 2 24)) ||| 2^(V 2 25)) ||| 2^(V 2 26)) ||| 2^(V 2 27)) ||| 2^(V 2 28)) ||| 2^(V 2 29)) ||| 2^(V 2 30)) ||| 2^(V 2 31)) = _
  rw [m2_16]
  decide +kernel
private theorem b2_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 2 i=true := by
  apply run_sound 2 16 32
  rw [m2_32]
  decide +kernel
private theorem m2_48 : umask 2 48 = 0x27fffffffffff := by
  change ((((((((((((((((umask 2 32 ||| 2^(V 2 32)) ||| 2^(V 2 33)) ||| 2^(V 2 34)) ||| 2^(V 2 35)) ||| 2^(V 2 36)) ||| 2^(V 2 37)) ||| 2^(V 2 38)) ||| 2^(V 2 39)) ||| 2^(V 2 40)) ||| 2^(V 2 41)) ||| 2^(V 2 42)) ||| 2^(V 2 43)) ||| 2^(V 2 44)) ||| 2^(V 2 45)) ||| 2^(V 2 46)) ||| 2^(V 2 47)) = _
  rw [m2_32]
  decide +kernel
private theorem b2_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 2 i=true := by
  apply run_sound 2 16 48
  rw [m2_48]
  decide +kernel
private theorem m2_64 : umask 2 64 = 0x27fffffffffffffff := by
  change ((((((((((((((((umask 2 48 ||| 2^(V 2 48)) ||| 2^(V 2 49)) ||| 2^(V 2 50)) ||| 2^(V 2 51)) ||| 2^(V 2 52)) ||| 2^(V 2 53)) ||| 2^(V 2 54)) ||| 2^(V 2 55)) ||| 2^(V 2 56)) ||| 2^(V 2 57)) ||| 2^(V 2 58)) ||| 2^(V 2 59)) ||| 2^(V 2 60)) ||| 2^(V 2 61)) ||| 2^(V 2 62)) ||| 2^(V 2 63)) = _
  rw [m2_48]
  decide +kernel
private theorem b2_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 2 i=true := by
  apply run_sound 2 16 64
  rw [m2_64]
  decide +kernel
private theorem m2_80 : umask 2 80 = 0x27fffffffffffffffffff := by
  change ((((((((((((((((umask 2 64 ||| 2^(V 2 64)) ||| 2^(V 2 65)) ||| 2^(V 2 66)) ||| 2^(V 2 67)) ||| 2^(V 2 68)) ||| 2^(V 2 69)) ||| 2^(V 2 70)) ||| 2^(V 2 71)) ||| 2^(V 2 72)) ||| 2^(V 2 73)) ||| 2^(V 2 74)) ||| 2^(V 2 75)) ||| 2^(V 2 76)) ||| 2^(V 2 77)) ||| 2^(V 2 78)) ||| 2^(V 2 79)) = _
  rw [m2_64]
  decide +kernel
private theorem b2_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 2 i=true := by
  apply run_sound 2 16 80
  rw [m2_80]
  decide +kernel
private theorem m2_96 : umask 2 96 = 0x27fffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 80 ||| 2^(V 2 80)) ||| 2^(V 2 81)) ||| 2^(V 2 82)) ||| 2^(V 2 83)) ||| 2^(V 2 84)) ||| 2^(V 2 85)) ||| 2^(V 2 86)) ||| 2^(V 2 87)) ||| 2^(V 2 88)) ||| 2^(V 2 89)) ||| 2^(V 2 90)) ||| 2^(V 2 91)) ||| 2^(V 2 92)) ||| 2^(V 2 93)) ||| 2^(V 2 94)) ||| 2^(V 2 95)) = _
  rw [m2_80]
  decide +kernel
private theorem b2_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 2 i=true := by
  apply run_sound 2 16 96
  rw [m2_96]
  decide +kernel
private theorem m2_112 : umask 2 112 = 0x27fffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 96 ||| 2^(V 2 96)) ||| 2^(V 2 97)) ||| 2^(V 2 98)) ||| 2^(V 2 99)) ||| 2^(V 2 100)) ||| 2^(V 2 101)) ||| 2^(V 2 102)) ||| 2^(V 2 103)) ||| 2^(V 2 104)) ||| 2^(V 2 105)) ||| 2^(V 2 106)) ||| 2^(V 2 107)) ||| 2^(V 2 108)) ||| 2^(V 2 109)) ||| 2^(V 2 110)) ||| 2^(V 2 111)) = _
  rw [m2_96]
  decide +kernel
private theorem b2_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 2 i=true := by
  apply run_sound 2 16 112
  rw [m2_112]
  decide +kernel
private theorem m2_128 : umask 2 128 = 0x27fffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 112 ||| 2^(V 2 112)) ||| 2^(V 2 113)) ||| 2^(V 2 114)) ||| 2^(V 2 115)) ||| 2^(V 2 116)) ||| 2^(V 2 117)) ||| 2^(V 2 118)) ||| 2^(V 2 119)) ||| 2^(V 2 120)) ||| 2^(V 2 121)) ||| 2^(V 2 122)) ||| 2^(V 2 123)) ||| 2^(V 2 124)) ||| 2^(V 2 125)) ||| 2^(V 2 126)) ||| 2^(V 2 127)) = _
  rw [m2_112]
  decide +kernel
private theorem b2_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 2 i=true := by
  apply run_sound 2 16 128
  rw [m2_128]
  decide +kernel
private theorem m2_144 : umask 2 144 = 0x27fffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 128 ||| 2^(V 2 128)) ||| 2^(V 2 129)) ||| 2^(V 2 130)) ||| 2^(V 2 131)) ||| 2^(V 2 132)) ||| 2^(V 2 133)) ||| 2^(V 2 134)) ||| 2^(V 2 135)) ||| 2^(V 2 136)) ||| 2^(V 2 137)) ||| 2^(V 2 138)) ||| 2^(V 2 139)) ||| 2^(V 2 140)) ||| 2^(V 2 141)) ||| 2^(V 2 142)) ||| 2^(V 2 143)) = _
  rw [m2_128]
  decide +kernel
private theorem b2_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 2 i=true := by
  apply run_sound 2 16 144
  rw [m2_144]
  decide +kernel
private theorem m2_160 : umask 2 160 = 0x27fffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 144 ||| 2^(V 2 144)) ||| 2^(V 2 145)) ||| 2^(V 2 146)) ||| 2^(V 2 147)) ||| 2^(V 2 148)) ||| 2^(V 2 149)) ||| 2^(V 2 150)) ||| 2^(V 2 151)) ||| 2^(V 2 152)) ||| 2^(V 2 153)) ||| 2^(V 2 154)) ||| 2^(V 2 155)) ||| 2^(V 2 156)) ||| 2^(V 2 157)) ||| 2^(V 2 158)) ||| 2^(V 2 159)) = _
  rw [m2_144]
  decide +kernel
private theorem b2_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 2 i=true := by
  apply run_sound 2 16 160
  rw [m2_160]
  decide +kernel
private theorem m2_176 : umask 2 176 = 0x27fffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 160 ||| 2^(V 2 160)) ||| 2^(V 2 161)) ||| 2^(V 2 162)) ||| 2^(V 2 163)) ||| 2^(V 2 164)) ||| 2^(V 2 165)) ||| 2^(V 2 166)) ||| 2^(V 2 167)) ||| 2^(V 2 168)) ||| 2^(V 2 169)) ||| 2^(V 2 170)) ||| 2^(V 2 171)) ||| 2^(V 2 172)) ||| 2^(V 2 173)) ||| 2^(V 2 174)) ||| 2^(V 2 175)) = _
  rw [m2_160]
  decide +kernel
private theorem b2_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 2 i=true := by
  apply run_sound 2 16 176
  rw [m2_176]
  decide +kernel
private theorem m2_192 : umask 2 192 = 0x27fffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 176 ||| 2^(V 2 176)) ||| 2^(V 2 177)) ||| 2^(V 2 178)) ||| 2^(V 2 179)) ||| 2^(V 2 180)) ||| 2^(V 2 181)) ||| 2^(V 2 182)) ||| 2^(V 2 183)) ||| 2^(V 2 184)) ||| 2^(V 2 185)) ||| 2^(V 2 186)) ||| 2^(V 2 187)) ||| 2^(V 2 188)) ||| 2^(V 2 189)) ||| 2^(V 2 190)) ||| 2^(V 2 191)) = _
  rw [m2_176]
  decide +kernel
private theorem b2_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 2 i=true := by
  apply run_sound 2 16 192
  rw [m2_192]
  decide +kernel
private theorem m2_208 : umask 2 208 = 0x27fffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 2 192 ||| 2^(V 2 192)) ||| 2^(V 2 193)) ||| 2^(V 2 194)) ||| 2^(V 2 195)) ||| 2^(V 2 196)) ||| 2^(V 2 197)) ||| 2^(V 2 198)) ||| 2^(V 2 199)) ||| 2^(V 2 200)) ||| 2^(V 2 201)) ||| 2^(V 2 202)) ||| 2^(V 2 203)) ||| 2^(V 2 204)) ||| 2^(V 2 205)) ||| 2^(V 2 206)) ||| 2^(V 2 207)) = _
  rw [m2_192]
  decide +kernel
private theorem b2_208 : ∀ i : ℕ, (208 ≤ i) → (i < 223) → testCell 2 i=true := by
  apply run_sound 2 15 208
  rw [m2_208]
  decide +kernel
private theorem c2 (i : ℕ) (hi : i<223) : testCell 2 i=true := by
  by_cases h0 : i<16
  · exact b2_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b2_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b2_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b2_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b2_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b2_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b2_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b2_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b2_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b2_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b2_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b2_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b2_192 i (by omega) h192
  exact b2_208 i (by omega) hi
private theorem m3_0 : umask 3 0 = 0 := rfl
private theorem b3_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 3 i=true := by
  apply run_sound 3 16 0
  rw [m3_0]
  decide +kernel
private theorem m3_16 : umask 3 16 = 0x1bfff := by
  change ((((((((((((((((umask 3 0 ||| 2^(V 3 0)) ||| 2^(V 3 1)) ||| 2^(V 3 2)) ||| 2^(V 3 3)) ||| 2^(V 3 4)) ||| 2^(V 3 5)) ||| 2^(V 3 6)) ||| 2^(V 3 7)) ||| 2^(V 3 8)) ||| 2^(V 3 9)) ||| 2^(V 3 10)) ||| 2^(V 3 11)) ||| 2^(V 3 12)) ||| 2^(V 3 13)) ||| 2^(V 3 14)) ||| 2^(V 3 15)) = _
  rw [m3_0]
  decide +kernel
private theorem b3_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 3 i=true := by
  apply run_sound 3 16 16
  rw [m3_16]
  decide +kernel
private theorem m3_32 : umask 3 32 = 0x1bfffffff := by
  change ((((((((((((((((umask 3 16 ||| 2^(V 3 16)) ||| 2^(V 3 17)) ||| 2^(V 3 18)) ||| 2^(V 3 19)) ||| 2^(V 3 20)) ||| 2^(V 3 21)) ||| 2^(V 3 22)) ||| 2^(V 3 23)) ||| 2^(V 3 24)) ||| 2^(V 3 25)) ||| 2^(V 3 26)) ||| 2^(V 3 27)) ||| 2^(V 3 28)) ||| 2^(V 3 29)) ||| 2^(V 3 30)) ||| 2^(V 3 31)) = _
  rw [m3_16]
  decide +kernel
private theorem b3_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 3 i=true := by
  apply run_sound 3 16 32
  rw [m3_32]
  decide +kernel
private theorem m3_48 : umask 3 48 = 0x1bfffffffffff := by
  change ((((((((((((((((umask 3 32 ||| 2^(V 3 32)) ||| 2^(V 3 33)) ||| 2^(V 3 34)) ||| 2^(V 3 35)) ||| 2^(V 3 36)) ||| 2^(V 3 37)) ||| 2^(V 3 38)) ||| 2^(V 3 39)) ||| 2^(V 3 40)) ||| 2^(V 3 41)) ||| 2^(V 3 42)) ||| 2^(V 3 43)) ||| 2^(V 3 44)) ||| 2^(V 3 45)) ||| 2^(V 3 46)) ||| 2^(V 3 47)) = _
  rw [m3_32]
  decide +kernel
private theorem b3_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 3 i=true := by
  apply run_sound 3 16 48
  rw [m3_48]
  decide +kernel
private theorem m3_64 : umask 3 64 = 0x1bfffffffffffffff := by
  change ((((((((((((((((umask 3 48 ||| 2^(V 3 48)) ||| 2^(V 3 49)) ||| 2^(V 3 50)) ||| 2^(V 3 51)) ||| 2^(V 3 52)) ||| 2^(V 3 53)) ||| 2^(V 3 54)) ||| 2^(V 3 55)) ||| 2^(V 3 56)) ||| 2^(V 3 57)) ||| 2^(V 3 58)) ||| 2^(V 3 59)) ||| 2^(V 3 60)) ||| 2^(V 3 61)) ||| 2^(V 3 62)) ||| 2^(V 3 63)) = _
  rw [m3_48]
  decide +kernel
private theorem b3_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 3 i=true := by
  apply run_sound 3 16 64
  rw [m3_64]
  decide +kernel
private theorem m3_80 : umask 3 80 = 0x1bfffffffffffffffffff := by
  change ((((((((((((((((umask 3 64 ||| 2^(V 3 64)) ||| 2^(V 3 65)) ||| 2^(V 3 66)) ||| 2^(V 3 67)) ||| 2^(V 3 68)) ||| 2^(V 3 69)) ||| 2^(V 3 70)) ||| 2^(V 3 71)) ||| 2^(V 3 72)) ||| 2^(V 3 73)) ||| 2^(V 3 74)) ||| 2^(V 3 75)) ||| 2^(V 3 76)) ||| 2^(V 3 77)) ||| 2^(V 3 78)) ||| 2^(V 3 79)) = _
  rw [m3_64]
  decide +kernel
private theorem b3_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 3 i=true := by
  apply run_sound 3 16 80
  rw [m3_80]
  decide +kernel
private theorem m3_96 : umask 3 96 = 0x1bfffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 80 ||| 2^(V 3 80)) ||| 2^(V 3 81)) ||| 2^(V 3 82)) ||| 2^(V 3 83)) ||| 2^(V 3 84)) ||| 2^(V 3 85)) ||| 2^(V 3 86)) ||| 2^(V 3 87)) ||| 2^(V 3 88)) ||| 2^(V 3 89)) ||| 2^(V 3 90)) ||| 2^(V 3 91)) ||| 2^(V 3 92)) ||| 2^(V 3 93)) ||| 2^(V 3 94)) ||| 2^(V 3 95)) = _
  rw [m3_80]
  decide +kernel
private theorem b3_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 3 i=true := by
  apply run_sound 3 16 96
  rw [m3_96]
  decide +kernel
private theorem m3_112 : umask 3 112 = 0x1bfffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 96 ||| 2^(V 3 96)) ||| 2^(V 3 97)) ||| 2^(V 3 98)) ||| 2^(V 3 99)) ||| 2^(V 3 100)) ||| 2^(V 3 101)) ||| 2^(V 3 102)) ||| 2^(V 3 103)) ||| 2^(V 3 104)) ||| 2^(V 3 105)) ||| 2^(V 3 106)) ||| 2^(V 3 107)) ||| 2^(V 3 108)) ||| 2^(V 3 109)) ||| 2^(V 3 110)) ||| 2^(V 3 111)) = _
  rw [m3_96]
  decide +kernel
private theorem b3_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 3 i=true := by
  apply run_sound 3 16 112
  rw [m3_112]
  decide +kernel
private theorem m3_128 : umask 3 128 = 0x1bfffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 112 ||| 2^(V 3 112)) ||| 2^(V 3 113)) ||| 2^(V 3 114)) ||| 2^(V 3 115)) ||| 2^(V 3 116)) ||| 2^(V 3 117)) ||| 2^(V 3 118)) ||| 2^(V 3 119)) ||| 2^(V 3 120)) ||| 2^(V 3 121)) ||| 2^(V 3 122)) ||| 2^(V 3 123)) ||| 2^(V 3 124)) ||| 2^(V 3 125)) ||| 2^(V 3 126)) ||| 2^(V 3 127)) = _
  rw [m3_112]
  decide +kernel
private theorem b3_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 3 i=true := by
  apply run_sound 3 16 128
  rw [m3_128]
  decide +kernel
private theorem m3_144 : umask 3 144 = 0x1bfffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 128 ||| 2^(V 3 128)) ||| 2^(V 3 129)) ||| 2^(V 3 130)) ||| 2^(V 3 131)) ||| 2^(V 3 132)) ||| 2^(V 3 133)) ||| 2^(V 3 134)) ||| 2^(V 3 135)) ||| 2^(V 3 136)) ||| 2^(V 3 137)) ||| 2^(V 3 138)) ||| 2^(V 3 139)) ||| 2^(V 3 140)) ||| 2^(V 3 141)) ||| 2^(V 3 142)) ||| 2^(V 3 143)) = _
  rw [m3_128]
  decide +kernel
private theorem b3_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 3 i=true := by
  apply run_sound 3 16 144
  rw [m3_144]
  decide +kernel
private theorem m3_160 : umask 3 160 = 0x1bfffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 144 ||| 2^(V 3 144)) ||| 2^(V 3 145)) ||| 2^(V 3 146)) ||| 2^(V 3 147)) ||| 2^(V 3 148)) ||| 2^(V 3 149)) ||| 2^(V 3 150)) ||| 2^(V 3 151)) ||| 2^(V 3 152)) ||| 2^(V 3 153)) ||| 2^(V 3 154)) ||| 2^(V 3 155)) ||| 2^(V 3 156)) ||| 2^(V 3 157)) ||| 2^(V 3 158)) ||| 2^(V 3 159)) = _
  rw [m3_144]
  decide +kernel
private theorem b3_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 3 i=true := by
  apply run_sound 3 16 160
  rw [m3_160]
  decide +kernel
private theorem m3_176 : umask 3 176 = 0x1bfffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 160 ||| 2^(V 3 160)) ||| 2^(V 3 161)) ||| 2^(V 3 162)) ||| 2^(V 3 163)) ||| 2^(V 3 164)) ||| 2^(V 3 165)) ||| 2^(V 3 166)) ||| 2^(V 3 167)) ||| 2^(V 3 168)) ||| 2^(V 3 169)) ||| 2^(V 3 170)) ||| 2^(V 3 171)) ||| 2^(V 3 172)) ||| 2^(V 3 173)) ||| 2^(V 3 174)) ||| 2^(V 3 175)) = _
  rw [m3_160]
  decide +kernel
private theorem b3_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 3 i=true := by
  apply run_sound 3 16 176
  rw [m3_176]
  decide +kernel
private theorem m3_192 : umask 3 192 = 0x1bfffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 176 ||| 2^(V 3 176)) ||| 2^(V 3 177)) ||| 2^(V 3 178)) ||| 2^(V 3 179)) ||| 2^(V 3 180)) ||| 2^(V 3 181)) ||| 2^(V 3 182)) ||| 2^(V 3 183)) ||| 2^(V 3 184)) ||| 2^(V 3 185)) ||| 2^(V 3 186)) ||| 2^(V 3 187)) ||| 2^(V 3 188)) ||| 2^(V 3 189)) ||| 2^(V 3 190)) ||| 2^(V 3 191)) = _
  rw [m3_176]
  decide +kernel
private theorem b3_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 3 i=true := by
  apply run_sound 3 16 192
  rw [m3_192]
  decide +kernel
private theorem m3_208 : umask 3 208 = 0x1bfffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 3 192 ||| 2^(V 3 192)) ||| 2^(V 3 193)) ||| 2^(V 3 194)) ||| 2^(V 3 195)) ||| 2^(V 3 196)) ||| 2^(V 3 197)) ||| 2^(V 3 198)) ||| 2^(V 3 199)) ||| 2^(V 3 200)) ||| 2^(V 3 201)) ||| 2^(V 3 202)) ||| 2^(V 3 203)) ||| 2^(V 3 204)) ||| 2^(V 3 205)) ||| 2^(V 3 206)) ||| 2^(V 3 207)) = _
  rw [m3_192]
  decide +kernel
private theorem b3_208 : ∀ i : ℕ, (208 ≤ i) → (i < 222) → testCell 3 i=true := by
  apply run_sound 3 14 208
  rw [m3_208]
  decide +kernel
private theorem c3 (i : ℕ) (hi : i<222) : testCell 3 i=true := by
  by_cases h0 : i<16
  · exact b3_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b3_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b3_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b3_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b3_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b3_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b3_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b3_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b3_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b3_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b3_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b3_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b3_192 i (by omega) h192
  exact b3_208 i (by omega) hi
private theorem m4_0 : umask 4 0 = 0 := rfl
private theorem b4_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 4 i=true := by
  apply run_sound 4 16 0
  rw [m4_0]
  decide +kernel
private theorem m4_16 : umask 4 16 = 0x4bfff := by
  change ((((((((((((((((umask 4 0 ||| 2^(V 4 0)) ||| 2^(V 4 1)) ||| 2^(V 4 2)) ||| 2^(V 4 3)) ||| 2^(V 4 4)) ||| 2^(V 4 5)) ||| 2^(V 4 6)) ||| 2^(V 4 7)) ||| 2^(V 4 8)) ||| 2^(V 4 9)) ||| 2^(V 4 10)) ||| 2^(V 4 11)) ||| 2^(V 4 12)) ||| 2^(V 4 13)) ||| 2^(V 4 14)) ||| 2^(V 4 15)) = _
  rw [m4_0]
  decide +kernel
private theorem b4_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 4 i=true := by
  apply run_sound 4 16 16
  rw [m4_16]
  decide +kernel
private theorem m4_32 : umask 4 32 = 0x4bfffffff := by
  change ((((((((((((((((umask 4 16 ||| 2^(V 4 16)) ||| 2^(V 4 17)) ||| 2^(V 4 18)) ||| 2^(V 4 19)) ||| 2^(V 4 20)) ||| 2^(V 4 21)) ||| 2^(V 4 22)) ||| 2^(V 4 23)) ||| 2^(V 4 24)) ||| 2^(V 4 25)) ||| 2^(V 4 26)) ||| 2^(V 4 27)) ||| 2^(V 4 28)) ||| 2^(V 4 29)) ||| 2^(V 4 30)) ||| 2^(V 4 31)) = _
  rw [m4_16]
  decide +kernel
private theorem b4_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 4 i=true := by
  apply run_sound 4 16 32
  rw [m4_32]
  decide +kernel
private theorem m4_48 : umask 4 48 = 0x4bfffffffffff := by
  change ((((((((((((((((umask 4 32 ||| 2^(V 4 32)) ||| 2^(V 4 33)) ||| 2^(V 4 34)) ||| 2^(V 4 35)) ||| 2^(V 4 36)) ||| 2^(V 4 37)) ||| 2^(V 4 38)) ||| 2^(V 4 39)) ||| 2^(V 4 40)) ||| 2^(V 4 41)) ||| 2^(V 4 42)) ||| 2^(V 4 43)) ||| 2^(V 4 44)) ||| 2^(V 4 45)) ||| 2^(V 4 46)) ||| 2^(V 4 47)) = _
  rw [m4_32]
  decide +kernel
private theorem b4_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 4 i=true := by
  apply run_sound 4 16 48
  rw [m4_48]
  decide +kernel
private theorem m4_64 : umask 4 64 = 0x4bfffffffffffffff := by
  change ((((((((((((((((umask 4 48 ||| 2^(V 4 48)) ||| 2^(V 4 49)) ||| 2^(V 4 50)) ||| 2^(V 4 51)) ||| 2^(V 4 52)) ||| 2^(V 4 53)) ||| 2^(V 4 54)) ||| 2^(V 4 55)) ||| 2^(V 4 56)) ||| 2^(V 4 57)) ||| 2^(V 4 58)) ||| 2^(V 4 59)) ||| 2^(V 4 60)) ||| 2^(V 4 61)) ||| 2^(V 4 62)) ||| 2^(V 4 63)) = _
  rw [m4_48]
  decide +kernel
private theorem b4_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 4 i=true := by
  apply run_sound 4 16 64
  rw [m4_64]
  decide +kernel
private theorem m4_80 : umask 4 80 = 0x4bfffffffffffffffffff := by
  change ((((((((((((((((umask 4 64 ||| 2^(V 4 64)) ||| 2^(V 4 65)) ||| 2^(V 4 66)) ||| 2^(V 4 67)) ||| 2^(V 4 68)) ||| 2^(V 4 69)) ||| 2^(V 4 70)) ||| 2^(V 4 71)) ||| 2^(V 4 72)) ||| 2^(V 4 73)) ||| 2^(V 4 74)) ||| 2^(V 4 75)) ||| 2^(V 4 76)) ||| 2^(V 4 77)) ||| 2^(V 4 78)) ||| 2^(V 4 79)) = _
  rw [m4_64]
  decide +kernel
private theorem b4_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 4 i=true := by
  apply run_sound 4 16 80
  rw [m4_80]
  decide +kernel
private theorem m4_96 : umask 4 96 = 0x4bfffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 80 ||| 2^(V 4 80)) ||| 2^(V 4 81)) ||| 2^(V 4 82)) ||| 2^(V 4 83)) ||| 2^(V 4 84)) ||| 2^(V 4 85)) ||| 2^(V 4 86)) ||| 2^(V 4 87)) ||| 2^(V 4 88)) ||| 2^(V 4 89)) ||| 2^(V 4 90)) ||| 2^(V 4 91)) ||| 2^(V 4 92)) ||| 2^(V 4 93)) ||| 2^(V 4 94)) ||| 2^(V 4 95)) = _
  rw [m4_80]
  decide +kernel
private theorem b4_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 4 i=true := by
  apply run_sound 4 16 96
  rw [m4_96]
  decide +kernel
private theorem m4_112 : umask 4 112 = 0x4bfffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 96 ||| 2^(V 4 96)) ||| 2^(V 4 97)) ||| 2^(V 4 98)) ||| 2^(V 4 99)) ||| 2^(V 4 100)) ||| 2^(V 4 101)) ||| 2^(V 4 102)) ||| 2^(V 4 103)) ||| 2^(V 4 104)) ||| 2^(V 4 105)) ||| 2^(V 4 106)) ||| 2^(V 4 107)) ||| 2^(V 4 108)) ||| 2^(V 4 109)) ||| 2^(V 4 110)) ||| 2^(V 4 111)) = _
  rw [m4_96]
  decide +kernel
private theorem b4_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 4 i=true := by
  apply run_sound 4 16 112
  rw [m4_112]
  decide +kernel
private theorem m4_128 : umask 4 128 = 0x4bfffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 112 ||| 2^(V 4 112)) ||| 2^(V 4 113)) ||| 2^(V 4 114)) ||| 2^(V 4 115)) ||| 2^(V 4 116)) ||| 2^(V 4 117)) ||| 2^(V 4 118)) ||| 2^(V 4 119)) ||| 2^(V 4 120)) ||| 2^(V 4 121)) ||| 2^(V 4 122)) ||| 2^(V 4 123)) ||| 2^(V 4 124)) ||| 2^(V 4 125)) ||| 2^(V 4 126)) ||| 2^(V 4 127)) = _
  rw [m4_112]
  decide +kernel
private theorem b4_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 4 i=true := by
  apply run_sound 4 16 128
  rw [m4_128]
  decide +kernel
private theorem m4_144 : umask 4 144 = 0x4bfffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 128 ||| 2^(V 4 128)) ||| 2^(V 4 129)) ||| 2^(V 4 130)) ||| 2^(V 4 131)) ||| 2^(V 4 132)) ||| 2^(V 4 133)) ||| 2^(V 4 134)) ||| 2^(V 4 135)) ||| 2^(V 4 136)) ||| 2^(V 4 137)) ||| 2^(V 4 138)) ||| 2^(V 4 139)) ||| 2^(V 4 140)) ||| 2^(V 4 141)) ||| 2^(V 4 142)) ||| 2^(V 4 143)) = _
  rw [m4_128]
  decide +kernel
private theorem b4_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 4 i=true := by
  apply run_sound 4 16 144
  rw [m4_144]
  decide +kernel
private theorem m4_160 : umask 4 160 = 0x4bfffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 144 ||| 2^(V 4 144)) ||| 2^(V 4 145)) ||| 2^(V 4 146)) ||| 2^(V 4 147)) ||| 2^(V 4 148)) ||| 2^(V 4 149)) ||| 2^(V 4 150)) ||| 2^(V 4 151)) ||| 2^(V 4 152)) ||| 2^(V 4 153)) ||| 2^(V 4 154)) ||| 2^(V 4 155)) ||| 2^(V 4 156)) ||| 2^(V 4 157)) ||| 2^(V 4 158)) ||| 2^(V 4 159)) = _
  rw [m4_144]
  decide +kernel
private theorem b4_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 4 i=true := by
  apply run_sound 4 16 160
  rw [m4_160]
  decide +kernel
private theorem m4_176 : umask 4 176 = 0x4bfffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 160 ||| 2^(V 4 160)) ||| 2^(V 4 161)) ||| 2^(V 4 162)) ||| 2^(V 4 163)) ||| 2^(V 4 164)) ||| 2^(V 4 165)) ||| 2^(V 4 166)) ||| 2^(V 4 167)) ||| 2^(V 4 168)) ||| 2^(V 4 169)) ||| 2^(V 4 170)) ||| 2^(V 4 171)) ||| 2^(V 4 172)) ||| 2^(V 4 173)) ||| 2^(V 4 174)) ||| 2^(V 4 175)) = _
  rw [m4_160]
  decide +kernel
private theorem b4_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 4 i=true := by
  apply run_sound 4 16 176
  rw [m4_176]
  decide +kernel
private theorem m4_192 : umask 4 192 = 0x4bfffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 176 ||| 2^(V 4 176)) ||| 2^(V 4 177)) ||| 2^(V 4 178)) ||| 2^(V 4 179)) ||| 2^(V 4 180)) ||| 2^(V 4 181)) ||| 2^(V 4 182)) ||| 2^(V 4 183)) ||| 2^(V 4 184)) ||| 2^(V 4 185)) ||| 2^(V 4 186)) ||| 2^(V 4 187)) ||| 2^(V 4 188)) ||| 2^(V 4 189)) ||| 2^(V 4 190)) ||| 2^(V 4 191)) = _
  rw [m4_176]
  decide +kernel
private theorem b4_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 4 i=true := by
  apply run_sound 4 16 192
  rw [m4_192]
  decide +kernel
private theorem m4_208 : umask 4 208 = 0x4bfffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 4 192 ||| 2^(V 4 192)) ||| 2^(V 4 193)) ||| 2^(V 4 194)) ||| 2^(V 4 195)) ||| 2^(V 4 196)) ||| 2^(V 4 197)) ||| 2^(V 4 198)) ||| 2^(V 4 199)) ||| 2^(V 4 200)) ||| 2^(V 4 201)) ||| 2^(V 4 202)) ||| 2^(V 4 203)) ||| 2^(V 4 204)) ||| 2^(V 4 205)) ||| 2^(V 4 206)) ||| 2^(V 4 207)) = _
  rw [m4_192]
  decide +kernel
private theorem b4_208 : ∀ i : ℕ, (208 ≤ i) → (i < 221) → testCell 4 i=true := by
  apply run_sound 4 13 208
  rw [m4_208]
  decide +kernel
private theorem c4 (i : ℕ) (hi : i<221) : testCell 4 i=true := by
  by_cases h0 : i<16
  · exact b4_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b4_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b4_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b4_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b4_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b4_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b4_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b4_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b4_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b4_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b4_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b4_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b4_192 i (by omega) h192
  exact b4_208 i (by omega) hi
private theorem m5_0 : umask 5 0 = 0 := rfl
private theorem b5_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 5 i=true := by
  apply run_sound 5 16 0
  rw [m5_0]
  decide +kernel
private theorem m5_16 : umask 5 16 = 0xd67ff := by
  change ((((((((((((((((umask 5 0 ||| 2^(V 5 0)) ||| 2^(V 5 1)) ||| 2^(V 5 2)) ||| 2^(V 5 3)) ||| 2^(V 5 4)) ||| 2^(V 5 5)) ||| 2^(V 5 6)) ||| 2^(V 5 7)) ||| 2^(V 5 8)) ||| 2^(V 5 9)) ||| 2^(V 5 10)) ||| 2^(V 5 11)) ||| 2^(V 5 12)) ||| 2^(V 5 13)) ||| 2^(V 5 14)) ||| 2^(V 5 15)) = _
  rw [m5_0]
  decide +kernel
private theorem b5_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 5 i=true := by
  apply run_sound 5 16 16
  rw [m5_16]
  decide +kernel
private theorem m5_32 : umask 5 32 = 0x24ddffffff := by
  change ((((((((((((((((umask 5 16 ||| 2^(V 5 16)) ||| 2^(V 5 17)) ||| 2^(V 5 18)) ||| 2^(V 5 19)) ||| 2^(V 5 20)) ||| 2^(V 5 21)) ||| 2^(V 5 22)) ||| 2^(V 5 23)) ||| 2^(V 5 24)) ||| 2^(V 5 25)) ||| 2^(V 5 26)) ||| 2^(V 5 27)) ||| 2^(V 5 28)) ||| 2^(V 5 29)) ||| 2^(V 5 30)) ||| 2^(V 5 31)) = _
  rw [m5_16]
  decide +kernel
private theorem b5_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 5 i=true := by
  apply run_sound 5 16 32
  rw [m5_32]
  decide +kernel
private theorem m5_48 : umask 5 48 = 0x2477ffffffffff := by
  change ((((((((((((((((umask 5 32 ||| 2^(V 5 32)) ||| 2^(V 5 33)) ||| 2^(V 5 34)) ||| 2^(V 5 35)) ||| 2^(V 5 36)) ||| 2^(V 5 37)) ||| 2^(V 5 38)) ||| 2^(V 5 39)) ||| 2^(V 5 40)) ||| 2^(V 5 41)) ||| 2^(V 5 42)) ||| 2^(V 5 43)) ||| 2^(V 5 44)) ||| 2^(V 5 45)) ||| 2^(V 5 46)) ||| 2^(V 5 47)) = _
  rw [m5_32]
  decide +kernel
private theorem b5_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 5 i=true := by
  apply run_sound 5 16 48
  rw [m5_48]
  decide +kernel
private theorem m5_64 : umask 5 64 = 0x24f5ffffffffffffff := by
  change ((((((((((((((((umask 5 48 ||| 2^(V 5 48)) ||| 2^(V 5 49)) ||| 2^(V 5 50)) ||| 2^(V 5 51)) ||| 2^(V 5 52)) ||| 2^(V 5 53)) ||| 2^(V 5 54)) ||| 2^(V 5 55)) ||| 2^(V 5 56)) ||| 2^(V 5 57)) ||| 2^(V 5 58)) ||| 2^(V 5 59)) ||| 2^(V 5 60)) ||| 2^(V 5 61)) ||| 2^(V 5 62)) ||| 2^(V 5 63)) = _
  rw [m5_48]
  decide +kernel
private theorem b5_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 5 i=true := by
  apply run_sound 5 16 64
  rw [m5_64]
  decide +kernel
private theorem m5_80 : umask 5 80 = 0x24f5ffffffffffffffffff := by
  change ((((((((((((((((umask 5 64 ||| 2^(V 5 64)) ||| 2^(V 5 65)) ||| 2^(V 5 66)) ||| 2^(V 5 67)) ||| 2^(V 5 68)) ||| 2^(V 5 69)) ||| 2^(V 5 70)) ||| 2^(V 5 71)) ||| 2^(V 5 72)) ||| 2^(V 5 73)) ||| 2^(V 5 74)) ||| 2^(V 5 75)) ||| 2^(V 5 76)) ||| 2^(V 5 77)) ||| 2^(V 5 78)) ||| 2^(V 5 79)) = _
  rw [m5_64]
  decide +kernel
private theorem b5_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 5 i=true := by
  apply run_sound 5 16 80
  rw [m5_80]
  decide +kernel
private theorem m5_96 : umask 5 96 = 0x24f5ffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 80 ||| 2^(V 5 80)) ||| 2^(V 5 81)) ||| 2^(V 5 82)) ||| 2^(V 5 83)) ||| 2^(V 5 84)) ||| 2^(V 5 85)) ||| 2^(V 5 86)) ||| 2^(V 5 87)) ||| 2^(V 5 88)) ||| 2^(V 5 89)) ||| 2^(V 5 90)) ||| 2^(V 5 91)) ||| 2^(V 5 92)) ||| 2^(V 5 93)) ||| 2^(V 5 94)) ||| 2^(V 5 95)) = _
  rw [m5_80]
  decide +kernel
private theorem b5_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 5 i=true := by
  apply run_sound 5 16 96
  rw [m5_96]
  decide +kernel
private theorem m5_112 : umask 5 112 = 0x24f5ffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 96 ||| 2^(V 5 96)) ||| 2^(V 5 97)) ||| 2^(V 5 98)) ||| 2^(V 5 99)) ||| 2^(V 5 100)) ||| 2^(V 5 101)) ||| 2^(V 5 102)) ||| 2^(V 5 103)) ||| 2^(V 5 104)) ||| 2^(V 5 105)) ||| 2^(V 5 106)) ||| 2^(V 5 107)) ||| 2^(V 5 108)) ||| 2^(V 5 109)) ||| 2^(V 5 110)) ||| 2^(V 5 111)) = _
  rw [m5_96]
  decide +kernel
private theorem b5_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 5 i=true := by
  apply run_sound 5 16 112
  rw [m5_112]
  decide +kernel
private theorem m5_128 : umask 5 128 = 0x24f5ffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 112 ||| 2^(V 5 112)) ||| 2^(V 5 113)) ||| 2^(V 5 114)) ||| 2^(V 5 115)) ||| 2^(V 5 116)) ||| 2^(V 5 117)) ||| 2^(V 5 118)) ||| 2^(V 5 119)) ||| 2^(V 5 120)) ||| 2^(V 5 121)) ||| 2^(V 5 122)) ||| 2^(V 5 123)) ||| 2^(V 5 124)) ||| 2^(V 5 125)) ||| 2^(V 5 126)) ||| 2^(V 5 127)) = _
  rw [m5_112]
  decide +kernel
private theorem b5_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 5 i=true := by
  apply run_sound 5 16 128
  rw [m5_128]
  decide +kernel
private theorem m5_144 : umask 5 144 = 0x24f5ffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 128 ||| 2^(V 5 128)) ||| 2^(V 5 129)) ||| 2^(V 5 130)) ||| 2^(V 5 131)) ||| 2^(V 5 132)) ||| 2^(V 5 133)) ||| 2^(V 5 134)) ||| 2^(V 5 135)) ||| 2^(V 5 136)) ||| 2^(V 5 137)) ||| 2^(V 5 138)) ||| 2^(V 5 139)) ||| 2^(V 5 140)) ||| 2^(V 5 141)) ||| 2^(V 5 142)) ||| 2^(V 5 143)) = _
  rw [m5_128]
  decide +kernel
private theorem b5_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 5 i=true := by
  apply run_sound 5 16 144
  rw [m5_144]
  decide +kernel
private theorem m5_160 : umask 5 160 = 0x24f5ffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 144 ||| 2^(V 5 144)) ||| 2^(V 5 145)) ||| 2^(V 5 146)) ||| 2^(V 5 147)) ||| 2^(V 5 148)) ||| 2^(V 5 149)) ||| 2^(V 5 150)) ||| 2^(V 5 151)) ||| 2^(V 5 152)) ||| 2^(V 5 153)) ||| 2^(V 5 154)) ||| 2^(V 5 155)) ||| 2^(V 5 156)) ||| 2^(V 5 157)) ||| 2^(V 5 158)) ||| 2^(V 5 159)) = _
  rw [m5_144]
  decide +kernel
private theorem b5_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 5 i=true := by
  apply run_sound 5 16 160
  rw [m5_160]
  decide +kernel
private theorem m5_176 : umask 5 176 = 0x24f5ffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 160 ||| 2^(V 5 160)) ||| 2^(V 5 161)) ||| 2^(V 5 162)) ||| 2^(V 5 163)) ||| 2^(V 5 164)) ||| 2^(V 5 165)) ||| 2^(V 5 166)) ||| 2^(V 5 167)) ||| 2^(V 5 168)) ||| 2^(V 5 169)) ||| 2^(V 5 170)) ||| 2^(V 5 171)) ||| 2^(V 5 172)) ||| 2^(V 5 173)) ||| 2^(V 5 174)) ||| 2^(V 5 175)) = _
  rw [m5_160]
  decide +kernel
private theorem b5_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 5 i=true := by
  apply run_sound 5 16 176
  rw [m5_176]
  decide +kernel
private theorem m5_192 : umask 5 192 = 0x24f5ffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 176 ||| 2^(V 5 176)) ||| 2^(V 5 177)) ||| 2^(V 5 178)) ||| 2^(V 5 179)) ||| 2^(V 5 180)) ||| 2^(V 5 181)) ||| 2^(V 5 182)) ||| 2^(V 5 183)) ||| 2^(V 5 184)) ||| 2^(V 5 185)) ||| 2^(V 5 186)) ||| 2^(V 5 187)) ||| 2^(V 5 188)) ||| 2^(V 5 189)) ||| 2^(V 5 190)) ||| 2^(V 5 191)) = _
  rw [m5_176]
  decide +kernel
private theorem b5_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 5 i=true := by
  apply run_sound 5 16 192
  rw [m5_192]
  decide +kernel
private theorem m5_208 : umask 5 208 = 0x24f5ffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 5 192 ||| 2^(V 5 192)) ||| 2^(V 5 193)) ||| 2^(V 5 194)) ||| 2^(V 5 195)) ||| 2^(V 5 196)) ||| 2^(V 5 197)) ||| 2^(V 5 198)) ||| 2^(V 5 199)) ||| 2^(V 5 200)) ||| 2^(V 5 201)) ||| 2^(V 5 202)) ||| 2^(V 5 203)) ||| 2^(V 5 204)) ||| 2^(V 5 205)) ||| 2^(V 5 206)) ||| 2^(V 5 207)) = _
  rw [m5_192]
  decide +kernel
private theorem b5_208 : ∀ i : ℕ, (208 ≤ i) → (i < 220) → testCell 5 i=true := by
  apply run_sound 5 12 208
  rw [m5_208]
  decide +kernel
private theorem c5 (i : ℕ) (hi : i<220) : testCell 5 i=true := by
  by_cases h0 : i<16
  · exact b5_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b5_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b5_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b5_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b5_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b5_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b5_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b5_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b5_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b5_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b5_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b5_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b5_192 i (by omega) h192
  exact b5_208 i (by omega) hi
private theorem m6_0 : umask 6 0 = 0 := rfl
private theorem b6_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 6 i=true := by
  apply run_sound 6 16 0
  rw [m6_0]
  decide +kernel
private theorem m6_16 : umask 6 16 = 0x8373ff := by
  change ((((((((((((((((umask 6 0 ||| 2^(V 6 0)) ||| 2^(V 6 1)) ||| 2^(V 6 2)) ||| 2^(V 6 3)) ||| 2^(V 6 4)) ||| 2^(V 6 5)) ||| 2^(V 6 6)) ||| 2^(V 6 7)) ||| 2^(V 6 8)) ||| 2^(V 6 9)) ||| 2^(V 6 10)) ||| 2^(V 6 11)) ||| 2^(V 6 12)) ||| 2^(V 6 13)) ||| 2^(V 6 14)) ||| 2^(V 6 15)) = _
  rw [m6_0]
  decide +kernel
private theorem b6_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 6 i=true := by
  apply run_sound 6 16 16
  rw [m6_16]
  decide +kernel
private theorem m6_32 : umask 6 32 = 0xb73ffffff := by
  change ((((((((((((((((umask 6 16 ||| 2^(V 6 16)) ||| 2^(V 6 17)) ||| 2^(V 6 18)) ||| 2^(V 6 19)) ||| 2^(V 6 20)) ||| 2^(V 6 21)) ||| 2^(V 6 22)) ||| 2^(V 6 23)) ||| 2^(V 6 24)) ||| 2^(V 6 25)) ||| 2^(V 6 26)) ||| 2^(V 6 27)) ||| 2^(V 6 28)) ||| 2^(V 6 29)) ||| 2^(V 6 30)) ||| 2^(V 6 31)) = _
  rw [m6_16]
  decide +kernel
private theorem b6_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 6 i=true := by
  apply run_sound 6 16 32
  rw [m6_32]
  decide +kernel
private theorem m6_48 : umask 6 48 = 0x4b72ffffffffff := by
  change ((((((((((((((((umask 6 32 ||| 2^(V 6 32)) ||| 2^(V 6 33)) ||| 2^(V 6 34)) ||| 2^(V 6 35)) ||| 2^(V 6 36)) ||| 2^(V 6 37)) ||| 2^(V 6 38)) ||| 2^(V 6 39)) ||| 2^(V 6 40)) ||| 2^(V 6 41)) ||| 2^(V 6 42)) ||| 2^(V 6 43)) ||| 2^(V 6 44)) ||| 2^(V 6 45)) ||| 2^(V 6 46)) ||| 2^(V 6 47)) = _
  rw [m6_32]
  decide +kernel
private theorem b6_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 6 i=true := by
  apply run_sound 6 16 48
  rw [m6_48]
  decide +kernel
private theorem m6_64 : umask 6 64 = 0xc972ffffffffffffff := by
  change ((((((((((((((((umask 6 48 ||| 2^(V 6 48)) ||| 2^(V 6 49)) ||| 2^(V 6 50)) ||| 2^(V 6 51)) ||| 2^(V 6 52)) ||| 2^(V 6 53)) ||| 2^(V 6 54)) ||| 2^(V 6 55)) ||| 2^(V 6 56)) ||| 2^(V 6 57)) ||| 2^(V 6 58)) ||| 2^(V 6 59)) ||| 2^(V 6 60)) ||| 2^(V 6 61)) ||| 2^(V 6 62)) ||| 2^(V 6 63)) = _
  rw [m6_48]
  decide +kernel
private theorem b6_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 6 i=true := by
  apply run_sound 6 16 64
  rw [m6_64]
  decide +kernel
private theorem m6_80 : umask 6 80 = 0x4b72ffffffffffffffffff := by
  change ((((((((((((((((umask 6 64 ||| 2^(V 6 64)) ||| 2^(V 6 65)) ||| 2^(V 6 66)) ||| 2^(V 6 67)) ||| 2^(V 6 68)) ||| 2^(V 6 69)) ||| 2^(V 6 70)) ||| 2^(V 6 71)) ||| 2^(V 6 72)) ||| 2^(V 6 73)) ||| 2^(V 6 74)) ||| 2^(V 6 75)) ||| 2^(V 6 76)) ||| 2^(V 6 77)) ||| 2^(V 6 78)) ||| 2^(V 6 79)) = _
  rw [m6_64]
  decide +kernel
private theorem b6_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 6 i=true := by
  apply run_sound 6 16 80
  rw [m6_80]
  decide +kernel
private theorem m6_96 : umask 6 96 = 0x4973ffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 80 ||| 2^(V 6 80)) ||| 2^(V 6 81)) ||| 2^(V 6 82)) ||| 2^(V 6 83)) ||| 2^(V 6 84)) ||| 2^(V 6 85)) ||| 2^(V 6 86)) ||| 2^(V 6 87)) ||| 2^(V 6 88)) ||| 2^(V 6 89)) ||| 2^(V 6 90)) ||| 2^(V 6 91)) ||| 2^(V 6 92)) ||| 2^(V 6 93)) ||| 2^(V 6 94)) ||| 2^(V 6 95)) = _
  rw [m6_80]
  decide +kernel
private theorem b6_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 6 i=true := by
  apply run_sound 6 16 96
  rw [m6_96]
  decide +kernel
private theorem m6_112 : umask 6 112 = 0x4973ffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 96 ||| 2^(V 6 96)) ||| 2^(V 6 97)) ||| 2^(V 6 98)) ||| 2^(V 6 99)) ||| 2^(V 6 100)) ||| 2^(V 6 101)) ||| 2^(V 6 102)) ||| 2^(V 6 103)) ||| 2^(V 6 104)) ||| 2^(V 6 105)) ||| 2^(V 6 106)) ||| 2^(V 6 107)) ||| 2^(V 6 108)) ||| 2^(V 6 109)) ||| 2^(V 6 110)) ||| 2^(V 6 111)) = _
  rw [m6_96]
  decide +kernel
private theorem b6_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 6 i=true := by
  apply run_sound 6 16 112
  rw [m6_112]
  decide +kernel
private theorem m6_128 : umask 6 128 = 0x4973ffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 112 ||| 2^(V 6 112)) ||| 2^(V 6 113)) ||| 2^(V 6 114)) ||| 2^(V 6 115)) ||| 2^(V 6 116)) ||| 2^(V 6 117)) ||| 2^(V 6 118)) ||| 2^(V 6 119)) ||| 2^(V 6 120)) ||| 2^(V 6 121)) ||| 2^(V 6 122)) ||| 2^(V 6 123)) ||| 2^(V 6 124)) ||| 2^(V 6 125)) ||| 2^(V 6 126)) ||| 2^(V 6 127)) = _
  rw [m6_112]
  decide +kernel
private theorem b6_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 6 i=true := by
  apply run_sound 6 16 128
  rw [m6_128]
  decide +kernel
private theorem m6_144 : umask 6 144 = 0x4973ffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 128 ||| 2^(V 6 128)) ||| 2^(V 6 129)) ||| 2^(V 6 130)) ||| 2^(V 6 131)) ||| 2^(V 6 132)) ||| 2^(V 6 133)) ||| 2^(V 6 134)) ||| 2^(V 6 135)) ||| 2^(V 6 136)) ||| 2^(V 6 137)) ||| 2^(V 6 138)) ||| 2^(V 6 139)) ||| 2^(V 6 140)) ||| 2^(V 6 141)) ||| 2^(V 6 142)) ||| 2^(V 6 143)) = _
  rw [m6_128]
  decide +kernel
private theorem b6_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 6 i=true := by
  apply run_sound 6 16 144
  rw [m6_144]
  decide +kernel
private theorem m6_160 : umask 6 160 = 0x4973ffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 144 ||| 2^(V 6 144)) ||| 2^(V 6 145)) ||| 2^(V 6 146)) ||| 2^(V 6 147)) ||| 2^(V 6 148)) ||| 2^(V 6 149)) ||| 2^(V 6 150)) ||| 2^(V 6 151)) ||| 2^(V 6 152)) ||| 2^(V 6 153)) ||| 2^(V 6 154)) ||| 2^(V 6 155)) ||| 2^(V 6 156)) ||| 2^(V 6 157)) ||| 2^(V 6 158)) ||| 2^(V 6 159)) = _
  rw [m6_144]
  decide +kernel
private theorem b6_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 6 i=true := by
  apply run_sound 6 16 160
  rw [m6_160]
  decide +kernel
private theorem m6_176 : umask 6 176 = 0x4973ffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 160 ||| 2^(V 6 160)) ||| 2^(V 6 161)) ||| 2^(V 6 162)) ||| 2^(V 6 163)) ||| 2^(V 6 164)) ||| 2^(V 6 165)) ||| 2^(V 6 166)) ||| 2^(V 6 167)) ||| 2^(V 6 168)) ||| 2^(V 6 169)) ||| 2^(V 6 170)) ||| 2^(V 6 171)) ||| 2^(V 6 172)) ||| 2^(V 6 173)) ||| 2^(V 6 174)) ||| 2^(V 6 175)) = _
  rw [m6_160]
  decide +kernel
private theorem b6_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 6 i=true := by
  apply run_sound 6 16 176
  rw [m6_176]
  decide +kernel
private theorem m6_192 : umask 6 192 = 0x4973ffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 176 ||| 2^(V 6 176)) ||| 2^(V 6 177)) ||| 2^(V 6 178)) ||| 2^(V 6 179)) ||| 2^(V 6 180)) ||| 2^(V 6 181)) ||| 2^(V 6 182)) ||| 2^(V 6 183)) ||| 2^(V 6 184)) ||| 2^(V 6 185)) ||| 2^(V 6 186)) ||| 2^(V 6 187)) ||| 2^(V 6 188)) ||| 2^(V 6 189)) ||| 2^(V 6 190)) ||| 2^(V 6 191)) = _
  rw [m6_176]
  decide +kernel
private theorem b6_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 6 i=true := by
  apply run_sound 6 16 192
  rw [m6_192]
  decide +kernel
private theorem m6_208 : umask 6 208 = 0x4973ffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 6 192 ||| 2^(V 6 192)) ||| 2^(V 6 193)) ||| 2^(V 6 194)) ||| 2^(V 6 195)) ||| 2^(V 6 196)) ||| 2^(V 6 197)) ||| 2^(V 6 198)) ||| 2^(V 6 199)) ||| 2^(V 6 200)) ||| 2^(V 6 201)) ||| 2^(V 6 202)) ||| 2^(V 6 203)) ||| 2^(V 6 204)) ||| 2^(V 6 205)) ||| 2^(V 6 206)) ||| 2^(V 6 207)) = _
  rw [m6_192]
  decide +kernel
private theorem b6_208 : ∀ i : ℕ, (208 ≤ i) → (i < 219) → testCell 6 i=true := by
  apply run_sound 6 11 208
  rw [m6_208]
  decide +kernel
private theorem c6 (i : ℕ) (hi : i<219) : testCell 6 i=true := by
  by_cases h0 : i<16
  · exact b6_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b6_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b6_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b6_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b6_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b6_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b6_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b6_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b6_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b6_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b6_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b6_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b6_192 i (by omega) h192
  exact b6_208 i (by omega) hi
private theorem m7_0 : umask 7 0 = 0 := rfl
private theorem b7_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 7 i=true := by
  apply run_sound 7 16 0
  rw [m7_0]
  decide +kernel
private theorem m7_16 : umask 7 16 = 0x100dfff := by
  change ((((((((((((((((umask 7 0 ||| 2^(V 7 0)) ||| 2^(V 7 1)) ||| 2^(V 7 2)) ||| 2^(V 7 3)) ||| 2^(V 7 4)) ||| 2^(V 7 5)) ||| 2^(V 7 6)) ||| 2^(V 7 7)) ||| 2^(V 7 8)) ||| 2^(V 7 9)) ||| 2^(V 7 10)) ||| 2^(V 7 11)) ||| 2^(V 7 12)) ||| 2^(V 7 13)) ||| 2^(V 7 14)) ||| 2^(V 7 15)) = _
  rw [m7_0]
  decide +kernel
private theorem b7_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 7 i=true := by
  apply run_sound 7 16 16
  rw [m7_16]
  decide +kernel
private theorem m7_32 : umask 7 32 = 0x10a57ffffff := by
  change ((((((((((((((((umask 7 16 ||| 2^(V 7 16)) ||| 2^(V 7 17)) ||| 2^(V 7 18)) ||| 2^(V 7 19)) ||| 2^(V 7 20)) ||| 2^(V 7 21)) ||| 2^(V 7 22)) ||| 2^(V 7 23)) ||| 2^(V 7 24)) ||| 2^(V 7 25)) ||| 2^(V 7 26)) ||| 2^(V 7 27)) ||| 2^(V 7 28)) ||| 2^(V 7 29)) ||| 2^(V 7 30)) ||| 2^(V 7 31)) = _
  rw [m7_16]
  decide +kernel
private theorem b7_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 7 i=true := by
  apply run_sound 7 16 32
  rw [m7_32]
  decide +kernel
private theorem m7_48 : umask 7 48 = 0x134fffffffffff := by
  change ((((((((((((((((umask 7 32 ||| 2^(V 7 32)) ||| 2^(V 7 33)) ||| 2^(V 7 34)) ||| 2^(V 7 35)) ||| 2^(V 7 36)) ||| 2^(V 7 37)) ||| 2^(V 7 38)) ||| 2^(V 7 39)) ||| 2^(V 7 40)) ||| 2^(V 7 41)) ||| 2^(V 7 42)) ||| 2^(V 7 43)) ||| 2^(V 7 44)) ||| 2^(V 7 45)) ||| 2^(V 7 46)) ||| 2^(V 7 47)) = _
  rw [m7_32]
  decide +kernel
private theorem b7_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 7 i=true := by
  apply run_sound 7 16 48
  rw [m7_48]
  decide +kernel
private theorem m7_64 : umask 7 64 = 0x1357ffffffffffffff := by
  change ((((((((((((((((umask 7 48 ||| 2^(V 7 48)) ||| 2^(V 7 49)) ||| 2^(V 7 50)) ||| 2^(V 7 51)) ||| 2^(V 7 52)) ||| 2^(V 7 53)) ||| 2^(V 7 54)) ||| 2^(V 7 55)) ||| 2^(V 7 56)) ||| 2^(V 7 57)) ||| 2^(V 7 58)) ||| 2^(V 7 59)) ||| 2^(V 7 60)) ||| 2^(V 7 61)) ||| 2^(V 7 62)) ||| 2^(V 7 63)) = _
  rw [m7_48]
  decide +kernel
private theorem b7_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 7 i=true := by
  apply run_sound 7 16 64
  rw [m7_64]
  decide +kernel
private theorem m7_80 : umask 7 80 = 0x1373ffffffffffffffffff := by
  change ((((((((((((((((umask 7 64 ||| 2^(V 7 64)) ||| 2^(V 7 65)) ||| 2^(V 7 66)) ||| 2^(V 7 67)) ||| 2^(V 7 68)) ||| 2^(V 7 69)) ||| 2^(V 7 70)) ||| 2^(V 7 71)) ||| 2^(V 7 72)) ||| 2^(V 7 73)) ||| 2^(V 7 74)) ||| 2^(V 7 75)) ||| 2^(V 7 76)) ||| 2^(V 7 77)) ||| 2^(V 7 78)) ||| 2^(V 7 79)) = _
  rw [m7_64]
  decide +kernel
private theorem b7_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 7 i=true := by
  apply run_sound 7 16 80
  rw [m7_80]
  decide +kernel
private theorem m7_96 : umask 7 96 = 0x377ffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 80 ||| 2^(V 7 80)) ||| 2^(V 7 81)) ||| 2^(V 7 82)) ||| 2^(V 7 83)) ||| 2^(V 7 84)) ||| 2^(V 7 85)) ||| 2^(V 7 86)) ||| 2^(V 7 87)) ||| 2^(V 7 88)) ||| 2^(V 7 89)) ||| 2^(V 7 90)) ||| 2^(V 7 91)) ||| 2^(V 7 92)) ||| 2^(V 7 93)) ||| 2^(V 7 94)) ||| 2^(V 7 95)) = _
  rw [m7_80]
  decide +kernel
private theorem b7_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 7 i=true := by
  apply run_sound 7 16 96
  rw [m7_96]
  decide +kernel
private theorem m7_112 : umask 7 112 = 0x377ffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 96 ||| 2^(V 7 96)) ||| 2^(V 7 97)) ||| 2^(V 7 98)) ||| 2^(V 7 99)) ||| 2^(V 7 100)) ||| 2^(V 7 101)) ||| 2^(V 7 102)) ||| 2^(V 7 103)) ||| 2^(V 7 104)) ||| 2^(V 7 105)) ||| 2^(V 7 106)) ||| 2^(V 7 107)) ||| 2^(V 7 108)) ||| 2^(V 7 109)) ||| 2^(V 7 110)) ||| 2^(V 7 111)) = _
  rw [m7_96]
  decide +kernel
private theorem b7_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 7 i=true := by
  apply run_sound 7 16 112
  rw [m7_112]
  decide +kernel
private theorem m7_128 : umask 7 128 = 0x377ffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 112 ||| 2^(V 7 112)) ||| 2^(V 7 113)) ||| 2^(V 7 114)) ||| 2^(V 7 115)) ||| 2^(V 7 116)) ||| 2^(V 7 117)) ||| 2^(V 7 118)) ||| 2^(V 7 119)) ||| 2^(V 7 120)) ||| 2^(V 7 121)) ||| 2^(V 7 122)) ||| 2^(V 7 123)) ||| 2^(V 7 124)) ||| 2^(V 7 125)) ||| 2^(V 7 126)) ||| 2^(V 7 127)) = _
  rw [m7_112]
  decide +kernel
private theorem b7_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 7 i=true := by
  apply run_sound 7 16 128
  rw [m7_128]
  decide +kernel
private theorem m7_144 : umask 7 144 = 0x377ffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 128 ||| 2^(V 7 128)) ||| 2^(V 7 129)) ||| 2^(V 7 130)) ||| 2^(V 7 131)) ||| 2^(V 7 132)) ||| 2^(V 7 133)) ||| 2^(V 7 134)) ||| 2^(V 7 135)) ||| 2^(V 7 136)) ||| 2^(V 7 137)) ||| 2^(V 7 138)) ||| 2^(V 7 139)) ||| 2^(V 7 140)) ||| 2^(V 7 141)) ||| 2^(V 7 142)) ||| 2^(V 7 143)) = _
  rw [m7_128]
  decide +kernel
private theorem b7_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 7 i=true := by
  apply run_sound 7 16 144
  rw [m7_144]
  decide +kernel
private theorem m7_160 : umask 7 160 = 0x377ffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 144 ||| 2^(V 7 144)) ||| 2^(V 7 145)) ||| 2^(V 7 146)) ||| 2^(V 7 147)) ||| 2^(V 7 148)) ||| 2^(V 7 149)) ||| 2^(V 7 150)) ||| 2^(V 7 151)) ||| 2^(V 7 152)) ||| 2^(V 7 153)) ||| 2^(V 7 154)) ||| 2^(V 7 155)) ||| 2^(V 7 156)) ||| 2^(V 7 157)) ||| 2^(V 7 158)) ||| 2^(V 7 159)) = _
  rw [m7_144]
  decide +kernel
private theorem b7_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 7 i=true := by
  apply run_sound 7 16 160
  rw [m7_160]
  decide +kernel
private theorem m7_176 : umask 7 176 = 0x377ffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 160 ||| 2^(V 7 160)) ||| 2^(V 7 161)) ||| 2^(V 7 162)) ||| 2^(V 7 163)) ||| 2^(V 7 164)) ||| 2^(V 7 165)) ||| 2^(V 7 166)) ||| 2^(V 7 167)) ||| 2^(V 7 168)) ||| 2^(V 7 169)) ||| 2^(V 7 170)) ||| 2^(V 7 171)) ||| 2^(V 7 172)) ||| 2^(V 7 173)) ||| 2^(V 7 174)) ||| 2^(V 7 175)) = _
  rw [m7_160]
  decide +kernel
private theorem b7_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 7 i=true := by
  apply run_sound 7 16 176
  rw [m7_176]
  decide +kernel
private theorem m7_192 : umask 7 192 = 0x377ffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 176 ||| 2^(V 7 176)) ||| 2^(V 7 177)) ||| 2^(V 7 178)) ||| 2^(V 7 179)) ||| 2^(V 7 180)) ||| 2^(V 7 181)) ||| 2^(V 7 182)) ||| 2^(V 7 183)) ||| 2^(V 7 184)) ||| 2^(V 7 185)) ||| 2^(V 7 186)) ||| 2^(V 7 187)) ||| 2^(V 7 188)) ||| 2^(V 7 189)) ||| 2^(V 7 190)) ||| 2^(V 7 191)) = _
  rw [m7_176]
  decide +kernel
private theorem b7_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 7 i=true := by
  apply run_sound 7 16 192
  rw [m7_192]
  decide +kernel
private theorem m7_208 : umask 7 208 = 0x377ffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 7 192 ||| 2^(V 7 192)) ||| 2^(V 7 193)) ||| 2^(V 7 194)) ||| 2^(V 7 195)) ||| 2^(V 7 196)) ||| 2^(V 7 197)) ||| 2^(V 7 198)) ||| 2^(V 7 199)) ||| 2^(V 7 200)) ||| 2^(V 7 201)) ||| 2^(V 7 202)) ||| 2^(V 7 203)) ||| 2^(V 7 204)) ||| 2^(V 7 205)) ||| 2^(V 7 206)) ||| 2^(V 7 207)) = _
  rw [m7_192]
  decide +kernel
private theorem b7_208 : ∀ i : ℕ, (208 ≤ i) → (i < 218) → testCell 7 i=true := by
  apply run_sound 7 10 208
  rw [m7_208]
  decide +kernel
private theorem c7 (i : ℕ) (hi : i<218) : testCell 7 i=true := by
  by_cases h0 : i<16
  · exact b7_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b7_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b7_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b7_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b7_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b7_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b7_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b7_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b7_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b7_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b7_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b7_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b7_192 i (by omega) h192
  exact b7_208 i (by omega) hi
private theorem m8_0 : umask 8 0 = 0 := rfl
private theorem b8_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 8 i=true := by
  apply run_sound 8 16 0
  rw [m8_0]
  decide +kernel
private theorem m8_16 : umask 8 16 = 0x18fd7f := by
  change ((((((((((((((((umask 8 0 ||| 2^(V 8 0)) ||| 2^(V 8 1)) ||| 2^(V 8 2)) ||| 2^(V 8 3)) ||| 2^(V 8 4)) ||| 2^(V 8 5)) ||| 2^(V 8 6)) ||| 2^(V 8 7)) ||| 2^(V 8 8)) ||| 2^(V 8 9)) ||| 2^(V 8 10)) ||| 2^(V 8 11)) ||| 2^(V 8 12)) ||| 2^(V 8 13)) ||| 2^(V 8 14)) ||| 2^(V 8 15)) = _
  rw [m8_0]
  decide +kernel
private theorem b8_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 8 i=true := by
  apply run_sound 8 16 16
  rw [m8_16]
  decide +kernel
private theorem m8_32 : umask 8 32 = 0x4132bffffff := by
  change ((((((((((((((((umask 8 16 ||| 2^(V 8 16)) ||| 2^(V 8 17)) ||| 2^(V 8 18)) ||| 2^(V 8 19)) ||| 2^(V 8 20)) ||| 2^(V 8 21)) ||| 2^(V 8 22)) ||| 2^(V 8 23)) ||| 2^(V 8 24)) ||| 2^(V 8 25)) ||| 2^(V 8 26)) ||| 2^(V 8 27)) ||| 2^(V 8 28)) ||| 2^(V 8 29)) ||| 2^(V 8 30)) ||| 2^(V 8 31)) = _
  rw [m8_16]
  decide +kernel
private theorem b8_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 8 i=true := by
  apply run_sound 8 16 32
  rw [m8_32]
  decide +kernel
private theorem m8_48 : umask 8 48 = 0xc12fffffffffff := by
  change ((((((((((((((((umask 8 32 ||| 2^(V 8 32)) ||| 2^(V 8 33)) ||| 2^(V 8 34)) ||| 2^(V 8 35)) ||| 2^(V 8 36)) ||| 2^(V 8 37)) ||| 2^(V 8 38)) ||| 2^(V 8 39)) ||| 2^(V 8 40)) ||| 2^(V 8 41)) ||| 2^(V 8 42)) ||| 2^(V 8 43)) ||| 2^(V 8 44)) ||| 2^(V 8 45)) ||| 2^(V 8 46)) ||| 2^(V 8 47)) = _
  rw [m8_32]
  decide +kernel
private theorem b8_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 8 i=true := by
  apply run_sound 8 16 48
  rw [m8_48]
  decide +kernel
private theorem m8_64 : umask 8 64 = 0xb2fffffffffffffff := by
  change ((((((((((((((((umask 8 48 ||| 2^(V 8 48)) ||| 2^(V 8 49)) ||| 2^(V 8 50)) ||| 2^(V 8 51)) ||| 2^(V 8 52)) ||| 2^(V 8 53)) ||| 2^(V 8 54)) ||| 2^(V 8 55)) ||| 2^(V 8 56)) ||| 2^(V 8 57)) ||| 2^(V 8 58)) ||| 2^(V 8 59)) ||| 2^(V 8 60)) ||| 2^(V 8 61)) ||| 2^(V 8 62)) ||| 2^(V 8 63)) = _
  rw [m8_48]
  decide +kernel
private theorem b8_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 8 i=true := by
  apply run_sound 8 16 64
  rw [m8_64]
  decide +kernel
private theorem m8_80 : umask 8 80 = 0xb6bffffffffffffffffff := by
  change ((((((((((((((((umask 8 64 ||| 2^(V 8 64)) ||| 2^(V 8 65)) ||| 2^(V 8 66)) ||| 2^(V 8 67)) ||| 2^(V 8 68)) ||| 2^(V 8 69)) ||| 2^(V 8 70)) ||| 2^(V 8 71)) ||| 2^(V 8 72)) ||| 2^(V 8 73)) ||| 2^(V 8 74)) ||| 2^(V 8 75)) ||| 2^(V 8 76)) ||| 2^(V 8 77)) ||| 2^(V 8 78)) ||| 2^(V 8 79)) = _
  rw [m8_64]
  decide +kernel
private theorem b8_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 8 i=true := by
  apply run_sound 8 16 80
  rw [m8_80]
  decide +kernel
private theorem m8_96 : umask 8 96 = 0xb6bffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 80 ||| 2^(V 8 80)) ||| 2^(V 8 81)) ||| 2^(V 8 82)) ||| 2^(V 8 83)) ||| 2^(V 8 84)) ||| 2^(V 8 85)) ||| 2^(V 8 86)) ||| 2^(V 8 87)) ||| 2^(V 8 88)) ||| 2^(V 8 89)) ||| 2^(V 8 90)) ||| 2^(V 8 91)) ||| 2^(V 8 92)) ||| 2^(V 8 93)) ||| 2^(V 8 94)) ||| 2^(V 8 95)) = _
  rw [m8_80]
  decide +kernel
private theorem b8_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 8 i=true := by
  apply run_sound 8 16 96
  rw [m8_96]
  decide +kernel
private theorem m8_112 : umask 8 112 = 0x20b6b7fffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 96 ||| 2^(V 8 96)) ||| 2^(V 8 97)) ||| 2^(V 8 98)) ||| 2^(V 8 99)) ||| 2^(V 8 100)) ||| 2^(V 8 101)) ||| 2^(V 8 102)) ||| 2^(V 8 103)) ||| 2^(V 8 104)) ||| 2^(V 8 105)) ||| 2^(V 8 106)) ||| 2^(V 8 107)) ||| 2^(V 8 108)) ||| 2^(V 8 109)) ||| 2^(V 8 110)) ||| 2^(V 8 111)) = _
  rw [m8_96]
  decide +kernel
private theorem b8_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 8 i=true := by
  apply run_sound 8 16 112
  rw [m8_112]
  decide +kernel
private theorem m8_128 : umask 8 128 = 0x20b2f7fffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 112 ||| 2^(V 8 112)) ||| 2^(V 8 113)) ||| 2^(V 8 114)) ||| 2^(V 8 115)) ||| 2^(V 8 116)) ||| 2^(V 8 117)) ||| 2^(V 8 118)) ||| 2^(V 8 119)) ||| 2^(V 8 120)) ||| 2^(V 8 121)) ||| 2^(V 8 122)) ||| 2^(V 8 123)) ||| 2^(V 8 124)) ||| 2^(V 8 125)) ||| 2^(V 8 126)) ||| 2^(V 8 127)) = _
  rw [m8_112]
  decide +kernel
private theorem b8_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 8 i=true := by
  apply run_sound 8 16 128
  rw [m8_128]
  decide +kernel
private theorem m8_144 : umask 8 144 = 0x2032fffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 128 ||| 2^(V 8 128)) ||| 2^(V 8 129)) ||| 2^(V 8 130)) ||| 2^(V 8 131)) ||| 2^(V 8 132)) ||| 2^(V 8 133)) ||| 2^(V 8 134)) ||| 2^(V 8 135)) ||| 2^(V 8 136)) ||| 2^(V 8 137)) ||| 2^(V 8 138)) ||| 2^(V 8 139)) ||| 2^(V 8 140)) ||| 2^(V 8 141)) ||| 2^(V 8 142)) ||| 2^(V 8 143)) = _
  rw [m8_128]
  decide +kernel
private theorem b8_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 8 i=true := by
  apply run_sound 8 16 144
  rw [m8_144]
  decide +kernel
private theorem m8_160 : umask 8 160 = 0x2032fffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 144 ||| 2^(V 8 144)) ||| 2^(V 8 145)) ||| 2^(V 8 146)) ||| 2^(V 8 147)) ||| 2^(V 8 148)) ||| 2^(V 8 149)) ||| 2^(V 8 150)) ||| 2^(V 8 151)) ||| 2^(V 8 152)) ||| 2^(V 8 153)) ||| 2^(V 8 154)) ||| 2^(V 8 155)) ||| 2^(V 8 156)) ||| 2^(V 8 157)) ||| 2^(V 8 158)) ||| 2^(V 8 159)) = _
  rw [m8_144]
  decide +kernel
private theorem b8_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 8 i=true := by
  apply run_sound 8 16 160
  rw [m8_160]
  decide +kernel
private theorem m8_176 : umask 8 176 = 0x2032fffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 160 ||| 2^(V 8 160)) ||| 2^(V 8 161)) ||| 2^(V 8 162)) ||| 2^(V 8 163)) ||| 2^(V 8 164)) ||| 2^(V 8 165)) ||| 2^(V 8 166)) ||| 2^(V 8 167)) ||| 2^(V 8 168)) ||| 2^(V 8 169)) ||| 2^(V 8 170)) ||| 2^(V 8 171)) ||| 2^(V 8 172)) ||| 2^(V 8 173)) ||| 2^(V 8 174)) ||| 2^(V 8 175)) = _
  rw [m8_160]
  decide +kernel
private theorem b8_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 8 i=true := by
  apply run_sound 8 16 176
  rw [m8_176]
  decide +kernel
private theorem m8_192 : umask 8 192 = 0x2032fffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 176 ||| 2^(V 8 176)) ||| 2^(V 8 177)) ||| 2^(V 8 178)) ||| 2^(V 8 179)) ||| 2^(V 8 180)) ||| 2^(V 8 181)) ||| 2^(V 8 182)) ||| 2^(V 8 183)) ||| 2^(V 8 184)) ||| 2^(V 8 185)) ||| 2^(V 8 186)) ||| 2^(V 8 187)) ||| 2^(V 8 188)) ||| 2^(V 8 189)) ||| 2^(V 8 190)) ||| 2^(V 8 191)) = _
  rw [m8_176]
  decide +kernel
private theorem b8_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 8 i=true := by
  apply run_sound 8 16 192
  rw [m8_192]
  decide +kernel
private theorem m8_208 : umask 8 208 = 0x2032fffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 8 192 ||| 2^(V 8 192)) ||| 2^(V 8 193)) ||| 2^(V 8 194)) ||| 2^(V 8 195)) ||| 2^(V 8 196)) ||| 2^(V 8 197)) ||| 2^(V 8 198)) ||| 2^(V 8 199)) ||| 2^(V 8 200)) ||| 2^(V 8 201)) ||| 2^(V 8 202)) ||| 2^(V 8 203)) ||| 2^(V 8 204)) ||| 2^(V 8 205)) ||| 2^(V 8 206)) ||| 2^(V 8 207)) = _
  rw [m8_192]
  decide +kernel
private theorem b8_208 : ∀ i : ℕ, (208 ≤ i) → (i < 217) → testCell 8 i=true := by
  apply run_sound 8 9 208
  rw [m8_208]
  decide +kernel
private theorem c8 (i : ℕ) (hi : i<217) : testCell 8 i=true := by
  by_cases h0 : i<16
  · exact b8_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b8_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b8_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b8_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b8_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b8_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b8_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b8_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b8_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b8_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b8_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b8_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b8_192 i (by omega) h192
  exact b8_208 i (by omega) hi
private theorem m9_0 : umask 9 0 = 0 := rfl
private theorem b9_0 : ∀ i : ℕ, (0 ≤ i) → (i < 16) → testCell 9 i=true := by
  apply run_sound 9 16 0
  rw [m9_0]
  decide +kernel
private theorem m9_16 : umask 9 16 = 0x47dbe7 := by
  change ((((((((((((((((umask 9 0 ||| 2^(V 9 0)) ||| 2^(V 9 1)) ||| 2^(V 9 2)) ||| 2^(V 9 3)) ||| 2^(V 9 4)) ||| 2^(V 9 5)) ||| 2^(V 9 6)) ||| 2^(V 9 7)) ||| 2^(V 9 8)) ||| 2^(V 9 9)) ||| 2^(V 9 10)) ||| 2^(V 9 11)) ||| 2^(V 9 12)) ||| 2^(V 9 13)) ||| 2^(V 9 14)) ||| 2^(V 9 15)) = _
  rw [m9_0]
  decide +kernel
private theorem b9_16 : ∀ i : ℕ, (16 ≤ i) → (i < 32) → testCell 9 i=true := by
  apply run_sound 9 16 16
  rw [m9_16]
  decide +kernel
private theorem m9_32 : umask 9 32 = 0x5e7ffffff := by
  change ((((((((((((((((umask 9 16 ||| 2^(V 9 16)) ||| 2^(V 9 17)) ||| 2^(V 9 18)) ||| 2^(V 9 19)) ||| 2^(V 9 20)) ||| 2^(V 9 21)) ||| 2^(V 9 22)) ||| 2^(V 9 23)) ||| 2^(V 9 24)) ||| 2^(V 9 25)) ||| 2^(V 9 26)) ||| 2^(V 9 27)) ||| 2^(V 9 28)) ||| 2^(V 9 29)) ||| 2^(V 9 30)) ||| 2^(V 9 31)) = _
  rw [m9_16]
  decide +kernel
private theorem b9_32 : ∀ i : ℕ, (32 ≤ i) → (i < 48) → testCell 9 i=true := by
  apply run_sound 9 16 32
  rw [m9_32]
  decide +kernel
private theorem m9_48 : umask 9 48 = 0x30cbdafffffffff := by
  change ((((((((((((((((umask 9 32 ||| 2^(V 9 32)) ||| 2^(V 9 33)) ||| 2^(V 9 34)) ||| 2^(V 9 35)) ||| 2^(V 9 36)) ||| 2^(V 9 37)) ||| 2^(V 9 38)) ||| 2^(V 9 39)) ||| 2^(V 9 40)) ||| 2^(V 9 41)) ||| 2^(V 9 42)) ||| 2^(V 9 43)) ||| 2^(V 9 44)) ||| 2^(V 9 45)) ||| 2^(V 9 46)) ||| 2^(V 9 47)) = _
  rw [m9_32]
  decide +kernel
private theorem b9_48 : ∀ i : ℕ, (48 ≤ i) → (i < 64) → testCell 9 i=true := by
  apply run_sound 9 16 48
  rw [m9_48]
  decide +kernel
private theorem m9_64 : umask 9 64 = 0x106dbefffffffffffff := by
  change ((((((((((((((((umask 9 48 ||| 2^(V 9 48)) ||| 2^(V 9 49)) ||| 2^(V 9 50)) ||| 2^(V 9 51)) ||| 2^(V 9 52)) ||| 2^(V 9 53)) ||| 2^(V 9 54)) ||| 2^(V 9 55)) ||| 2^(V 9 56)) ||| 2^(V 9 57)) ||| 2^(V 9 58)) ||| 2^(V 9 59)) ||| 2^(V 9 60)) ||| 2^(V 9 61)) ||| 2^(V 9 62)) ||| 2^(V 9 63)) = _
  rw [m9_48]
  decide +kernel
private theorem b9_64 : ∀ i : ℕ, (64 ≤ i) → (i < 80) → testCell 9 i=true := by
  apply run_sound 9 16 64
  rw [m9_64]
  decide +kernel
private theorem m9_80 : umask 9 80 = 0x8dcdefffffffffffffffff := by
  change ((((((((((((((((umask 9 64 ||| 2^(V 9 64)) ||| 2^(V 9 65)) ||| 2^(V 9 66)) ||| 2^(V 9 67)) ||| 2^(V 9 68)) ||| 2^(V 9 69)) ||| 2^(V 9 70)) ||| 2^(V 9 71)) ||| 2^(V 9 72)) ||| 2^(V 9 73)) ||| 2^(V 9 74)) ||| 2^(V 9 75)) ||| 2^(V 9 76)) ||| 2^(V 9 77)) ||| 2^(V 9 78)) ||| 2^(V 9 79)) = _
  rw [m9_64]
  decide +kernel
private theorem b9_80 : ∀ i : ℕ, (80 ≤ i) → (i < 96) → testCell 9 i=true := by
  apply run_sound 9 16 80
  rw [m9_80]
  decide +kernel
private theorem m9_96 : umask 9 96 = 0xfc3ffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 80 ||| 2^(V 9 80)) ||| 2^(V 9 81)) ||| 2^(V 9 82)) ||| 2^(V 9 83)) ||| 2^(V 9 84)) ||| 2^(V 9 85)) ||| 2^(V 9 86)) ||| 2^(V 9 87)) ||| 2^(V 9 88)) ||| 2^(V 9 89)) ||| 2^(V 9 90)) ||| 2^(V 9 91)) ||| 2^(V 9 92)) ||| 2^(V 9 93)) ||| 2^(V 9 94)) ||| 2^(V 9 95)) = _
  rw [m9_80]
  decide +kernel
private theorem b9_96 : ∀ i : ℕ, (96 ≤ i) → (i < 112) → testCell 9 i=true := by
  apply run_sound 9 16 96
  rw [m9_96]
  decide +kernel
private theorem m9_112 : umask 9 112 = 0xdcc3efffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 96 ||| 2^(V 9 96)) ||| 2^(V 9 97)) ||| 2^(V 9 98)) ||| 2^(V 9 99)) ||| 2^(V 9 100)) ||| 2^(V 9 101)) ||| 2^(V 9 102)) ||| 2^(V 9 103)) ||| 2^(V 9 104)) ||| 2^(V 9 105)) ||| 2^(V 9 106)) ||| 2^(V 9 107)) ||| 2^(V 9 108)) ||| 2^(V 9 109)) ||| 2^(V 9 110)) ||| 2^(V 9 111)) = _
  rw [m9_96]
  decide +kernel
private theorem b9_112 : ∀ i : ℕ, (112 ≤ i) → (i < 128) → testCell 9 i=true := by
  apply run_sound 9 16 112
  rw [m9_112]
  decide +kernel
private theorem m9_128 : umask 9 128 = 0x39c3ffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 112 ||| 2^(V 9 112)) ||| 2^(V 9 113)) ||| 2^(V 9 114)) ||| 2^(V 9 115)) ||| 2^(V 9 116)) ||| 2^(V 9 117)) ||| 2^(V 9 118)) ||| 2^(V 9 119)) ||| 2^(V 9 120)) ||| 2^(V 9 121)) ||| 2^(V 9 122)) ||| 2^(V 9 123)) ||| 2^(V 9 124)) ||| 2^(V 9 125)) ||| 2^(V 9 126)) ||| 2^(V 9 127)) = _
  rw [m9_112]
  decide +kernel
private theorem b9_128 : ∀ i : ℕ, (128 ≤ i) → (i < 144) → testCell 9 i=true := by
  apply run_sound 9 16 128
  rw [m9_128]
  decide +kernel
private theorem m9_144 : umask 9 144 = 0x9cc6ffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 128 ||| 2^(V 9 128)) ||| 2^(V 9 129)) ||| 2^(V 9 130)) ||| 2^(V 9 131)) ||| 2^(V 9 132)) ||| 2^(V 9 133)) ||| 2^(V 9 134)) ||| 2^(V 9 135)) ||| 2^(V 9 136)) ||| 2^(V 9 137)) ||| 2^(V 9 138)) ||| 2^(V 9 139)) ||| 2^(V 9 140)) ||| 2^(V 9 141)) ||| 2^(V 9 142)) ||| 2^(V 9 143)) = _
  rw [m9_128]
  decide +kernel
private theorem b9_144 : ∀ i : ℕ, (144 ≤ i) → (i < 160) → testCell 9 i=true := by
  apply run_sound 9 16 144
  rw [m9_144]
  decide +kernel
private theorem m9_160 : umask 9 160 = 0xdc7ffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 144 ||| 2^(V 9 144)) ||| 2^(V 9 145)) ||| 2^(V 9 146)) ||| 2^(V 9 147)) ||| 2^(V 9 148)) ||| 2^(V 9 149)) ||| 2^(V 9 150)) ||| 2^(V 9 151)) ||| 2^(V 9 152)) ||| 2^(V 9 153)) ||| 2^(V 9 154)) ||| 2^(V 9 155)) ||| 2^(V 9 156)) ||| 2^(V 9 157)) ||| 2^(V 9 158)) ||| 2^(V 9 159)) = _
  rw [m9_144]
  decide +kernel
private theorem b9_160 : ∀ i : ℕ, (160 ≤ i) → (i < 176) → testCell 9 i=true := by
  apply run_sound 9 16 160
  rw [m9_160]
  decide +kernel
private theorem m9_176 : umask 9 176 = 0x9cc7efffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 160 ||| 2^(V 9 160)) ||| 2^(V 9 161)) ||| 2^(V 9 162)) ||| 2^(V 9 163)) ||| 2^(V 9 164)) ||| 2^(V 9 165)) ||| 2^(V 9 166)) ||| 2^(V 9 167)) ||| 2^(V 9 168)) ||| 2^(V 9 169)) ||| 2^(V 9 170)) ||| 2^(V 9 171)) ||| 2^(V 9 172)) ||| 2^(V 9 173)) ||| 2^(V 9 174)) ||| 2^(V 9 175)) = _
  rw [m9_160]
  decide +kernel
private theorem b9_176 : ∀ i : ℕ, (176 ≤ i) → (i < 192) → testCell 9 i=true := by
  apply run_sound 9 16 176
  rw [m9_176]
  decide +kernel
private theorem m9_192 : umask 9 192 = 0x19c7ffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 176 ||| 2^(V 9 176)) ||| 2^(V 9 177)) ||| 2^(V 9 178)) ||| 2^(V 9 179)) ||| 2^(V 9 180)) ||| 2^(V 9 181)) ||| 2^(V 9 182)) ||| 2^(V 9 183)) ||| 2^(V 9 184)) ||| 2^(V 9 185)) ||| 2^(V 9 186)) ||| 2^(V 9 187)) ||| 2^(V 9 188)) ||| 2^(V 9 189)) ||| 2^(V 9 190)) ||| 2^(V 9 191)) = _
  rw [m9_176]
  decide +kernel
private theorem b9_192 : ∀ i : ℕ, (192 ≤ i) → (i < 208) → testCell 9 i=true := by
  apply run_sound 9 16 192
  rw [m9_192]
  decide +kernel
private theorem m9_208 : umask 9 208 = 0x9cc6ffffffffffffffffffffffffffffffffffffffffffffffffff := by
  change ((((((((((((((((umask 9 192 ||| 2^(V 9 192)) ||| 2^(V 9 193)) ||| 2^(V 9 194)) ||| 2^(V 9 195)) ||| 2^(V 9 196)) ||| 2^(V 9 197)) ||| 2^(V 9 198)) ||| 2^(V 9 199)) ||| 2^(V 9 200)) ||| 2^(V 9 201)) ||| 2^(V 9 202)) ||| 2^(V 9 203)) ||| 2^(V 9 204)) ||| 2^(V 9 205)) ||| 2^(V 9 206)) ||| 2^(V 9 207)) = _
  rw [m9_192]
  decide +kernel
private theorem b9_208 : ∀ i : ℕ, (208 ≤ i) → (i < 216) → testCell 9 i=true := by
  apply run_sound 9 8 208
  rw [m9_208]
  decide +kernel
private theorem c9 (i : ℕ) (hi : i<216) : testCell 9 i=true := by
  by_cases h0 : i<16
  · exact b9_0 i (by omega) h0
  by_cases h16 : i<32
  · exact b9_16 i (by omega) h16
  by_cases h32 : i<48
  · exact b9_32 i (by omega) h32
  by_cases h48 : i<64
  · exact b9_48 i (by omega) h48
  by_cases h64 : i<80
  · exact b9_64 i (by omega) h64
  by_cases h80 : i<96
  · exact b9_80 i (by omega) h80
  by_cases h96 : i<112
  · exact b9_96 i (by omega) h96
  by_cases h112 : i<128
  · exact b9_112 i (by omega) h112
  by_cases h128 : i<144
  · exact b9_128 i (by omega) h128
  by_cases h144 : i<160
  · exact b9_144 i (by omega) h144
  by_cases h160 : i<176
  · exact b9_160 i (by omega) h160
  by_cases h176 : i<192
  · exact b9_176 i (by omega) h176
  by_cases h192 : i<208
  · exact b9_192 i (by omega) h192
  exact b9_208 i (by omega) hi
theorem finiteTests (c : ℕ) (hc : c<10) (r : ℕ) (hr : r<225-c) : testCell c r=true := by
  interval_cases c
  · exact c0 r hr
  · exact c1 r hr
  · exact c2 r hr
  · exact c3 r hr
  · exact c4 r hr
  · exact c5 r hr
  · exact c6 r hr
  · exact c7 r hr
  · exact c8 r hr
  · exact c9 r hr
theorem edge (c : ℕ) (hc : c<10) :
    umask c (start c+64) = (2^64-1) ||| (umask c (start c) <<< 64) := by
  interval_cases c
  · change umask 0 128 = (2^64-1) ||| (umask 0 64 <<< 64)
    rw [m0_128, m0_64]
    decide +kernel
  · change (umask 1 128 ||| 2^(V 1 128)) = (2^64-1) ||| ((umask 1 64 ||| 2^(V 1 64)) <<< 64)
    rw [m1_128, m1_64]
    decide +kernel
  · change ((umask 2 128 ||| 2^(V 2 128)) ||| 2^(V 2 129)) = (2^64-1) ||| (((umask 2 64 ||| 2^(V 2 64)) ||| 2^(V 2 65)) <<< 64)
    rw [m2_128, m2_64]
    decide +kernel
  · change (((umask 3 128 ||| 2^(V 3 128)) ||| 2^(V 3 129)) ||| 2^(V 3 130)) = (2^64-1) ||| ((((umask 3 64 ||| 2^(V 3 64)) ||| 2^(V 3 65)) ||| 2^(V 3 66)) <<< 64)
    rw [m3_128, m3_64]
    decide +kernel
  · change ((((umask 4 128 ||| 2^(V 4 128)) ||| 2^(V 4 129)) ||| 2^(V 4 130)) ||| 2^(V 4 131)) = (2^64-1) ||| (((((umask 4 64 ||| 2^(V 4 64)) ||| 2^(V 4 65)) ||| 2^(V 4 66)) ||| 2^(V 4 67)) <<< 64)
    rw [m4_128, m4_64]
    decide +kernel
  · change (((((umask 5 128 ||| 2^(V 5 128)) ||| 2^(V 5 129)) ||| 2^(V 5 130)) ||| 2^(V 5 131)) ||| 2^(V 5 132)) = (2^64-1) ||| ((((((umask 5 64 ||| 2^(V 5 64)) ||| 2^(V 5 65)) ||| 2^(V 5 66)) ||| 2^(V 5 67)) ||| 2^(V 5 68)) <<< 64)
    rw [m5_128, m5_64]
    decide +kernel
  · change ((((((((((umask 6 144 ||| 2^(V 6 144)) ||| 2^(V 6 145)) ||| 2^(V 6 146)) ||| 2^(V 6 147)) ||| 2^(V 6 148)) ||| 2^(V 6 149)) ||| 2^(V 6 150)) ||| 2^(V 6 151)) ||| 2^(V 6 152)) ||| 2^(V 6 153)) = (2^64-1) ||| (((((((((((umask 6 80 ||| 2^(V 6 80)) ||| 2^(V 6 81)) ||| 2^(V 6 82)) ||| 2^(V 6 83)) ||| 2^(V 6 84)) ||| 2^(V 6 85)) ||| 2^(V 6 86)) ||| 2^(V 6 87)) ||| 2^(V 6 88)) ||| 2^(V 6 89)) <<< 64)
    rw [m6_144, m6_80]
    decide +kernel
  · change (((((((((((umask 7 144 ||| 2^(V 7 144)) ||| 2^(V 7 145)) ||| 2^(V 7 146)) ||| 2^(V 7 147)) ||| 2^(V 7 148)) ||| 2^(V 7 149)) ||| 2^(V 7 150)) ||| 2^(V 7 151)) ||| 2^(V 7 152)) ||| 2^(V 7 153)) ||| 2^(V 7 154)) = (2^64-1) ||| ((((((((((((umask 7 80 ||| 2^(V 7 80)) ||| 2^(V 7 81)) ||| 2^(V 7 82)) ||| 2^(V 7 83)) ||| 2^(V 7 84)) ||| 2^(V 7 85)) ||| 2^(V 7 86)) ||| 2^(V 7 87)) ||| 2^(V 7 88)) ||| 2^(V 7 89)) ||| 2^(V 7 90)) <<< 64)
    rw [m7_144, m7_80]
    decide +kernel
  · change (((umask 8 192 ||| 2^(V 8 192)) ||| 2^(V 8 193)) ||| 2^(V 8 194)) = (2^64-1) ||| ((((umask 8 128 ||| 2^(V 8 128)) ||| 2^(V 8 129)) ||| 2^(V 8 130)) <<< 64)
    rw [m8_192, m8_128]
    decide +kernel
  · change (((((((((((umask 9 192 ||| 2^(V 9 192)) ||| 2^(V 9 193)) ||| 2^(V 9 194)) ||| 2^(V 9 195)) ||| 2^(V 9 196)) ||| 2^(V 9 197)) ||| 2^(V 9 198)) ||| 2^(V 9 199)) ||| 2^(V 9 200)) ||| 2^(V 9 201)) ||| 2^(V 9 202)) = (2^64-1) ||| ((((((((((((umask 9 128 ||| 2^(V 9 128)) ||| 2^(V 9 129)) ||| 2^(V 9 130)) ||| 2^(V 9 131)) ||| 2^(V 9 132)) ||| 2^(V 9 133)) ||| 2^(V 9 134)) ||| 2^(V 9 135)) ||| 2^(V 9 136)) ||| 2^(V 9 137)) ||| 2^(V 9 138)) <<< 64)
    rw [m9_192, m9_128]
    decide +kernel
theorem starts_ok (c : ℕ) (hc : c<10) : c ≤ start c ∧ start c+64 ≤ 225-c ∧
    ∀ j<c, start j+(c-j) ≤ start c := by
  constructor
  · interval_cases c <;> decide +kernel
  constructor
  · interval_cases c <;> decide +kernel
  intro j hj
  interval_cases c <;> interval_cases j <;> decide +kernel
end QueenCertificate

namespace QueenCertificate
open Finset OMA.S_oeis_a269526 QueenMath

private theorem match_used {F : ℕ → ℕ → ℕ} (h : Law F) {c r : ℕ} (hc : c<10) (hr : r≤225-c) :
    used F c r=used V c r := by
  apply image_congr
  intro j hj
  exact agreement h _ _ finiteTests hc (by have := mem_range.mp hj; omega)

private theorem padded {F : ℕ → ℕ → ℕ} (h : Law F) {c : ℕ} (hc : c<10) :
    used F c (start c+64) = pad 64 (used F c (start c)) := by
  have ub := (starts_ok c hc).2.1
  rw [match_used h hc ub, match_used h hc (by omega)]
  ext y
  have bits := congrArg (fun m : ℕ => m.testBit y) (edge c hc)
  have e : (umask c (start c+64)).testBit y=true ↔
      y<64 ∨ 64≤y ∧ (umask c (start c)).testBit (y-64)=true := by
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
  rw [← bit_used, e, bit_used]
  simp only [pad,shift,mem_union,mem_range,mem_image]
  constructor
  · rintro (l|⟨lo,mem⟩)
    · exact Or.inl l
    · exact Or.inr ⟨y-64,mem,by omega⟩
  · rintro (l|⟨i,mem,eq⟩)
    · exact Or.inl l
    · exact Or.inr ⟨by omega,by simpa [←eq] using mem⟩

theorem translates {F : ℕ → ℕ → ℕ} (h : Law F) (c : ℕ) (hc : c<10) :
    ∀ r≥start c,F c (r+64)=F c r+64 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    apply propagate h c (start c) 64 (padded h hc)
    intro r hr
    obtain ⟨sc,_,prior⟩ := starts_ok c hc
    apply external_shift_of _ _ _ _ (by omega)
    intro j hj t ht
    have := prior j hj
    exact ih j hj (by omega) t (by omega)

theorem counter {F : ℕ → ℕ → ℕ} (h : Law F) :
    ¬ ∃ R : ℕ, ∀ r≥R,F 9 (r+16)=F 9 r+16 := by
  have a : F 9 139 = 151 := (agreement h 9 139 finiteTests (by decide) (by decide)).trans (by decide +kernel)
  have b : F 9 155 = 163 := (agreement h 9 155 finiteTests (by decide) (by decide)).trans (by decide +kernel)
  have high : start 9 = 139 := by decide +kernel
  have step (q : ℕ) (hq : 139≤q) (k : ℕ) : F 9 (q+64*k)=F 9 q+64*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, translates h 9 (by decide) _ (by rw [high]; omega), ih]
      omega
  rintro ⟨R,hr⟩
  have x := hr (139+64*R) (by omega)
  rw [show 139+64*R+16=155+64*R by omega, step _ (by decide) R, step _ (by decide) R, a, b] at x
  omega
end QueenCertificate

namespace QueenApplication
open OMA.S_oeis_a269526 QueenCertificate

private lemma table_entry (c r : ℕ) (hc : c<10) (hr : r<225-c) : T c r=V c r :=
  agreement QueenMath.law_T c r finiteTests hc hr

theorem short_onset : ((A 7 4:ℤ)-A 6 4 = -4 ∧ (A 71 4:ℤ)-A 70 4 = -1) := by
  have a : T 3 5=6 := (table_entry 3 5 (by decide) (by decide)).trans (by decide +kernel)
  have b : T 3 6=2 := (table_entry 3 6 (by decide) (by decide)).trans (by decide +kernel)
  have c : T 3 69=70 := (table_entry 3 69 (by decide) (by decide)).trans (by decide +kernel)
  have d : T 3 70=69 := (table_entry 3 70 (by decide) (by decide)).trans (by decide +kernel)
  change (((T 3 6+1:ℕ):ℤ)-(T 3 5+1:ℕ) = -4 ∧
    ((T 3 70+1:ℕ):ℤ)-(T 3 69+1:ℕ) = -1)
  rw [a,b,c,d]
  decide
end QueenApplication

open OMA.S_oeis_a269526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269526.main := by
  have hp := QueenMath.all_periodic QueenMath.law_T
  have hc := QueenCertificate.counter QueenMath.law_T
  have hi := QueenMath.no_increment (hp 9) hc
  have hr : QueenCertificate.start 9=139 := by decide +kernel
  have h64 (r : ℕ) (h : 139≤r) := QueenCertificate.translates QueenMath.law_T 9 (by decide) r (by rwa [hr])
  exact ⟨hp,fun k _ => QueenMath.one_based_differences k,QueenApplication.short_onset,
    h64,hc,hi,QueenMath.no_denominator hi⟩
end
