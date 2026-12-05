import OMAReductions.R_arxiv_2609_05358_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2609_05358

private theorem mex0 (t : Finset ℕ) : mex t = 0 ↔ 0 ∉ t := by
  unfold mex
  constructor
  · intro h; exact h ▸ Nat.find_spec (Infinite.exists_notMem_finset t)
  · intro h; exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h)

private theorem low {a b x : ℕ} (hab : a<b) (hx : x<a) : grundy {a,b} x=0 := by
  rw [grundy,mex0]; intro hm
  obtain ⟨s,_,_⟩ := Finset.mem_image.mp hm
  obtain ⟨hm,_,hs⟩ := Finset.mem_filter.mp s.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm; omega

private theorem zero_iff {a b x : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤2*a) (hx : x<a+b) :
    grundy {a,b} x=0 ↔ x<a := by
  refine ⟨fun he => ?_,low hab⟩
  by_contra! hh
  have hmove : ∃ s ∈ ({a,b} : Finset ℕ), (0<s ∧ s≤x) ∧ x-s<a := by
    by_cases h : x<2*a
    · exact ⟨a,by simp,⟨ha,by omega⟩,by omega⟩
    · exact ⟨b,by simp,⟨by omega,by omega⟩,by omega⟩
  obtain ⟨s,hm,hr,hs⟩ := hmove
  rw [grundy,mex0] at he
  exact he (Finset.mem_image.mpr ⟨⟨s,Finset.mem_filter.mpr ⟨hm,hr⟩⟩,Finset.mem_attach _ _,low hab hs⟩)

private theorem bounds {a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤2*a) (z : ZMod (a+b)) :
    (z ∈ Zset a b ↔ z.val<a) ∧ (z ∈ Dset a b ↔ a≤z.val ∧ z.val<b) ∧
    (z ∈ Lam a b ↔ a≤z.val ∧ z.val<b) := by
  letI : NeZero (a+b) := ⟨by omega⟩
  have zv := z.val_lt
  have aux (s : Finset ℕ) (hh : ∀ x ∈ s, x<a+b) :
      z ∈ s.image (fun x : ℕ => (x : ZMod (a+b))) ↔ z.val ∈ s := by
    constructor
    · rintro h; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      rwa [ZMod.val_natCast_of_lt (hh x hx)]
    · intro h; exact Finset.mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val _⟩
  unfold Zset Dset Lam
  rw [aux _ (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
      aux _ (fun x hx => by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2; omega),
      aux _ (fun x hx => by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2; omega)]
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,ne_eq,zero_iff ha hab hb zv]; omega

private theorem sum_cases {m : ℕ} [NeZero m] (u v : ZMod m) :
    (u+v).val=u.val+v.val ∨ (u+v).val+m=u.val+v.val := by
  by_cases h : u.val + v.val < m
  · exact Or.inl (ZMod.val_add_of_lt h)
  · exact Or.inr (ZMod.val_add_val_of_le (by omega)).symm

theorem OMA.solution : OMA.R_arxiv_2609_05358_R1_H2_R1.H1 := by
  intro a b c ha hab hb
  letI : NeZero (a+b) := ⟨by omega⟩
  let C : ZMod (a+b) := c
  let D : ZMod (a+b) := (b-a : ℕ)
  have hc : C.val=c%(a+b) := ZMod.val_natCast ..
  have hd : D.val=b-a := ZMod.val_natCast_of_lt (by omega)
  have hC := C.val_lt
  have hz := bounds ha hab hb
  constructor
  · intro h; by_contra! bad
    have sm : C.val < b-a := by omega
    have pos : 0<C.val := by omega
    have hzero : (0 : ZMod (a+b)) ∈ Zset a b := (hz 0).1.mpr (by simpa)
    rcases h with h | h | h
    · apply Finset.disjoint_left.mp h ((hz C).1.mpr (by omega))
      exact Finset.mem_image.mpr ⟨0,hzero,zero_add _⟩
    · have e : (D-C).val=b-a-C.val := by rw [ZMod.val_sub (by omega),hd]
      apply Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨(hz (D-C)).1.mpr (by omega),by omega⟩)
      exact Finset.mem_image.mpr ⟨0,hzero,zero_add _⟩
    · let A : ZMod (a+b) := a
      have hA : A.val=a := ZMod.val_natCast_of_lt (by omega)
      have e : (A+C).val=a+C.val := by rw [ZMod.val_add_of_lt (by omega),hA]
      have hm : A ∈ Dset a b := (hz A).2.1.mpr (by omega)
      exact Finset.disjoint_left.mp h.2 (Finset.mem_image.mpr ⟨A,hm,rfl⟩) ((hz (A+C)).2.2.mpr (by omega))
  · intro h
    by_cases h1 : C.val=0 ∨ b ≤ C.val
    · right; left; apply Finset.disjoint_left.mpr; intro x hx hm
      obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨z,hz',he⟩ := Finset.mem_image.mp hm
      change z+(D-C)=x at he
      have eq : x+C=z+D := by rw [← he]; abel
      have wz := (hz z).1.mp hz'
      have small : (z+D).val=z.val+D.val := ZMod.val_add_of_lt (by omega)
      have w := sum_cases x C; rw [eq,small] at w; omega
    · by_cases h2 : a ≤ C.val
      · left; apply Finset.disjoint_left.mpr; intro x hx hm
        obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hm
        have wz := (hz z).1.mp hz'; have wx := (hz (z+C)).1.mp hx
        have w := sum_cases z C; omega
      · right; right
        have ex (z : ZMod (a+b)) (wz : a≤z.val ∧ z.val<b) : b≤(z+C).val := by
          rw [ZMod.val_add_of_lt (by omega)]; omega
        constructor <;> apply Finset.disjoint_left.mpr <;> intro x hx hm <;>
          obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hx
        · have w := ex z ((hz z).2.2.mp hz'); have u := (hz (z+C)).1.mp hm; omega
        · have w := ex z ((hz z).2.1.mp hz'); have u := (hz (z+C)).2.2.mp hm; omega
