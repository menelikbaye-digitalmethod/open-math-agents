import OMAStatements.S_oeis_a375009

open OMA.S_oeis_a375009
open Finset

private lemma crt_cover (g : ℕ) (L : List ℕ) (hL : ∀ h ∈ L, 0 < h ∧ h < g) :
    ∃ A r : ℕ, 0 < A ∧ 6 ∣ A ∧ r ≡ 1 [MOD 6] ∧
      (∀ h ∈ L, ∃ q : ℕ, q.Prime ∧ g+2 < q ∧ q ∣ A ∧ q ∣ r+h) ∧
      (∀ q : ℕ, q.Prime → q ∣ A → q = 2 ∨ q = 3 ∨
        (g+2 < q ∧ ∃ h ∈ L, q ∣ r+h)) := by
  induction L with
  | nil =>
    refine ⟨6,1,by decide,dvd_refl 6,Nat.ModEq.refl _,by simp,?_⟩
    intro q hq hq6
    have h := hq.dvd_mul.mp (show q ∣ 2*3 from by simpa using hq6)
    rcases h with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  | cons h L ih =>
    have hh := hL h (by simp)
    have hLt : ∀ t ∈ L, 0<t ∧ t<g := by intro t ht; exact hL t (by simp [ht])
    obtain ⟨A,r,hA,h6,hr,hcover,hprimes⟩ := ih hLt
    obtain ⟨q,hqgt,hq⟩ := Nat.exists_infinite_primes (A+g+3)
    have hqg : g+2 < q := by omega
    have hqh : h < q := by omega
    have hcop : A.Coprime q := ((hq.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hA (by omega))).symm
    let R := Nat.chineseRemainder hcop r (q-h)
    have hRA : (R:ℕ) ≡ r [MOD A] := R.property.1
    have hRq : (R:ℕ) ≡ q-h [MOD q] := R.property.2
    have hdiv : q ∣ (R:ℕ)+h := by
      apply Nat.modEq_zero_iff_dvd.mp
      have hc := hRq.add (Nat.ModEq.refl h)
      have heq : q-h+h=q := by omega
      rw [heq] at hc
      exact hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))
    refine ⟨A*q,R,Nat.mul_pos hA hq.pos,dvd_mul_of_dvd_left h6 q,(hRA.of_dvd h6).trans hr,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨q,hq,hqg,dvd_mul_left q A,hdiv⟩
      · obtain ⟨p,hp,hpg,hpA,hpd⟩ := hcover t ht
        refine ⟨p,hp,hpg,dvd_mul_of_dvd_left hpA q,?_⟩
        apply Nat.modEq_zero_iff_dvd.mp
        exact ((hRA.of_dvd hpA).add (Nat.ModEq.refl t)).trans (Nat.modEq_zero_iff_dvd.mpr hpd)
    · intro p hp hpd
      rcases hp.dvd_mul.mp hpd with hpA | hpq
      · rcases hprimes p hp hpA with he | he | ⟨hpg,t,ht,htdiv⟩
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · refine Or.inr (Or.inr ⟨hpg,t,by simp [ht],?_⟩)
          apply Nat.modEq_zero_iff_dvd.mp
          exact ((hRA.of_dvd hpA).add (Nat.ModEq.refl t)).trans (Nat.modEq_zero_iff_dvd.mpr htdiv)
      · have hpqeq : p=q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        subst p
        exact Or.inr (Or.inr ⟨hqg,h,by simp,hdiv⟩)
private lemma avoid_three (p g : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ z : ZMod p, z ≠ 0 ∧ z ≠ 2 ∧ z + (g : ZMod p) ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := {0, 2, -(g : ZMod p)}
  have hs : S.card ≤ 3 := by
    dsimp [S]
    calc _ ≤ ({2, -(g : ZMod p)} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({-(g : ZMod p)} : Finset (ZMod p)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = 3 := by simp
  have hex : ∃ z : ZMod p, z ∉ S := by
    by_contra! h
    have hu : (Finset.univ : Finset (ZMod p)) ⊆ S := by intro z _; exact h z
    have hc := Finset.card_le_card hu
    rw [Finset.card_univ, ZMod.card] at hc
    omega
  obtain ⟨z,hz⟩ := hex
  have hh : z ≠ 0 ∧ z ≠ 2 ∧ z ≠ -(g : ZMod p) := by simpa [S] using hz
  refine ⟨z,hh.1,hh.2.1,?_⟩
  intro hz0
  apply hh.2.2
  exact eq_neg_of_add_eq_zero_left hz0
private lemma covered_avoids (g r p h : ℕ) (_hp : p.Prime) (hpg : g+2<p)
    (hh : 0<h ∧ h<g) (hd : p ∣ r+h) :
    (r : ZMod p) - 2 ≠ 0 ∧ (r : ZMod p) ≠ 0 ∧ (r : ZMod p) + g ≠ 0 := by
  let : NeZero p := ⟨_hp.ne_zero⟩
  have hz : (r : ZMod p) + h = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hd
  have hh0 : (h : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hh.1 (by omega)
  have hh2 : ((h+2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hgh : ((g-h : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hghcast : ((g-h : ℕ) : ZMod p) = (g : ZMod p) - h := by
    rw [Nat.cast_sub (by omega)]
  constructor
  · intro hbad; apply hh2; push_cast; linear_combination hz - hbad
  constructor
  · intro hbad; apply hh0; linear_combination hz - hbad
  · intro hbad; apply hgh; rw [hghcast]; linear_combination hbad - hz
private lemma prescribed_safe (g A r p : ℕ) (hg2 : g % 2 = 0) (hg3 : g % 3 ≠ 2)
    (hL : ∀ h ∈ Finset.Ico 1 g, 0<h ∧ h<g)
    (hr : r ≡ 1 [MOD 6]) (hp : p.Prime) (hpA : p ∣ A)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ A → q = 2 ∨ q = 3 ∨
        (g+2 < q ∧ ∃ h ∈ (Finset.Ico 1 g).toList, q ∣ r+h)) :
    (r : ZMod p) - 2 ≠ 0 ∧ (r : ZMod p) ≠ 0 ∧ (r : ZMod p) + g ≠ 0 := by
  rcases hprimes p hp hpA with hp2 | hp3 | ⟨hpg,h,hh,hd⟩
  · subst p
    have hr2 := hr.of_dvd (show 2 ∣ 6 by decide)
    have hrz : (r:ZMod 2)=1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hr2
    have hgz : (g:ZMod 2)=0 := by
      rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']; simpa using hg2
    rw [hrz,hgz]; norm_num <;> decide
  · subst p
    have hr3 := hr.of_dvd (show 3 ∣ 6 by decide)
    have hrz : (r:ZMod 3)=1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hr3
    have hg0 : g%3=0 ∨ g%3=1 := by have := Nat.mod_lt g (by decide : 0<3); omega
    rcases hg0 with hg0 | hg1
    · have hgz : (g:ZMod 3)=0 := by rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff']; simpa using hg0
      rw [hrz,hgz]; norm_num <;> decide
    · have hgz : (g:ZMod 3)=1 := by rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff']; simpa using hg1
      rw [hrz,hgz]; norm_num <;> decide
  · apply covered_avoids g r p h hp hpg
    · exact hL h (Finset.mem_toList.mp hh)
    · exact hd

private lemma local_parameter (g A r p : ℕ) (hg2 : g % 2 = 0) (hg3 : g % 3 ≠ 2)
    (hL : ∀ h ∈ Finset.Ico 1 g, 0<h ∧ h<g)
    (h6 : 6 ∣ A) (hr : r ≡ 1 [MOD 6]) (hp : p.Prime)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ A → q = 2 ∨ q = 3 ∨
        (g+2 < q ∧ ∃ h ∈ (Finset.Ico 1 g).toList, q ∣ r+h)) :
    ∃ m : ℕ, ((A*m+r : ℕ) : ZMod p) - 2 ≠ 0 ∧
      ((A*m+r : ℕ) : ZMod p) ≠ 0 ∧ ((A*m+r : ℕ) : ZMod p) + g ≠ 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  by_cases hpA : p ∣ A
  · refine ⟨0, ?_⟩
    simpa using prescribed_safe g A r p hg2 hg3 hL hr hp hpA hprimes
  · have hp2 : p ≠ 2 := by intro he; subst p; exact hpA (dvd_trans (by decide : 2 ∣ 6) h6)
    have hp3 : p ≠ 3 := by intro he; subst p; exact hpA (dvd_trans (by decide : 3 ∣ 6) h6)
    have hp5 : 5 ≤ p := by have h := hp.two_le; have hm := hp.eq_two_or_odd; omega
    obtain ⟨z,hz0,hz2,hzg⟩ := avoid_three p g hp hp5
    have hA : (A:ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpA
    let u : ZMod p := (z-r)/(A:ZMod p)
    have hu : (A:ZMod p)*u+r=z := by dsimp [u]; field_simp; ring
    refine ⟨u.val, ?_⟩
    have hc : ((A*u.val+r : ℕ):ZMod p)=z := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hu
    rw [hc]
    exact ⟨sub_ne_zero.mpr hz2,hz0,hzg⟩
private def coefficient (A : ℕ) (_ : Fin 3) : ℤ := A
private def intercept (r g : ℕ) : Fin 3 → ℤ := ![(r:ℤ)-2, r, (r:ℤ)+g]

private lemma admissible_forms (g A r : ℕ) (hg2 : g % 2 = 0) (hg3 : g % 3 ≠ 2)
    (h6 : 6 ∣ A) (hr : r ≡ 1 [MOD 6])
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ A → q = 2 ∨ q = 3 ∨
        (g+2 < q ∧ ∃ h ∈ (Finset.Ico 1 g).toList, q ∣ r+h)) :
    ∀ p : ℕ, p.Prime → ∃ m : ℤ,
      ¬ (p:ℤ) ∣ ∏ i : Fin 3, (coefficient A i*m + intercept r g i) := by
  intro p hp
  have hL : ∀ h ∈ Finset.Ico 1 g, 0<h ∧ h<g := by simp; omega
  obtain ⟨m,hm1,hm2,hm3⟩ := local_parameter g A r p hg2 hg3 hL h6 hr hp hprimes
  refine ⟨m,?_⟩
  rw [Fin.prod_univ_three]
  simp only [coefficient, intercept, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  intro hd
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  push_cast at hzero
  have hm1' : (A:ZMod p)*m+r-2 ≠ 0 := by simpa using hm1
  have hm2' : (A:ZMod p)*m+r ≠ 0 := by simpa using hm2
  have hm3' : (A:ZMod p)*m+r+g ≠ 0 := by simpa using hm3
  let : Fact p.Prime := ⟨hp⟩
  apply (mul_ne_zero (mul_ne_zero hm1' hm2') hm3')
  convert hzero using 1 <;> ring
private lemma gap_infinite (D : DicksonConjecture) (g : ℕ) (hg : 1 ≤ g) (hg2 : g%2=0) (hg3 : g%3≠2) :
    Set.Infinite {Q : ℕ | GapPair g Q} := by
  classical
  let L := (Finset.Ico 1 g).toList
  have hL : ∀ h ∈ L, 0<h ∧ h<g := by
    intro h hh
    have := Finset.mem_Ico.mp (Finset.mem_toList.mp hh)
    omega
  obtain ⟨A,r,hA,h6,hr,hcover,hprimes⟩ := crt_cover g L hL
  have hadm := admissible_forms g A r hg2 hg3 h6 hr hprimes
  have hinf := D 3 (coefficient A) (intercept r g) (by intro i; dsimp [coefficient]; exact_mod_cast hA) hadm
  let T : Set ℕ := {m | ∀ i : Fin 3, 0 < coefficient A i*m + intercept r g i ∧
      (coefficient A i*m + intercept r g i).natAbs.Prime}
  have hT : T.Infinite := hinf
  have hT' : (T \ Set.Iic 2).Infinite := hT.sdiff (Set.finite_Iic 2)
  apply Set.infinite_of_injOn_mapsTo (f := fun m => A*m+r) ?_ ?_ hT'
  · intro x hx y hy he
    change A*x+r=A*y+r at he
    exact Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel he)
  · intro m hm
    have hm3 : 3 ≤ m := by have := hm.2; simp only [Set.mem_Iic, not_le] at this; omega
    have hqA : A < A*m+r := by nlinarith
    let Q := A*m+r
    have hq2 : 2 ≤ Q := by dsimp [Q]; nlinarith
    have hf0 := (hm.1 : m ∈ T) 0
    have hf1 := (hm.1 : m ∈ T) 1
    have hf2 := (hm.1 : m ∈ T) 2
    simp [coefficient,intercept] at hf0 hf1 hf2
    have hform0 : (A:ℤ)*m+((r:ℤ)-2)=((Q-2:ℕ):ℤ) := by
      rw [Nat.cast_sub hq2]; dsimp [Q]; push_cast <;> ring
    have hform1 : (A:ℤ)*m+r=(Q:ℤ) := by simp [Q]
    have hform2 : (A:ℤ)*m+((r:ℤ)+g)=((Q+g:ℕ):ℤ) := by dsimp [Q]; push_cast; ring
    rw [hform0,Int.natAbs_natCast] at hf0
    rw [hform1,Int.natAbs_natCast] at hf1
    rw [hform2,Int.natAbs_natCast] at hf2
    change GapPair g Q
    refine ⟨hq2,hf0.2,hf1.2,hf2.2,?_,?_⟩
    · intro x hx hxp
      have hxq : x=Q-1 := by have := Finset.mem_Ioo.mp hx; omega
      subst x
      have hQ2 : Q%2=1 := by
        have hdiv : 2 ∣ A := dvd_trans (by decide : 2 ∣ 6) h6
        have hmod := hr.of_dvd (show 2 ∣ 6 by decide)
        unfold Nat.ModEq at hmod
        have hz : A % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
        dsimp [Q]
        simp [Nat.add_mod, Nat.mul_mod, hz, hmod]
      have hxodd := hxp.eq_two_or_odd
      have hA6 : 6 ≤ A := Nat.le_of_dvd hA h6
      have hQbig : 4 ≤ Q := by dsimp [Q]; nlinarith [Nat.mul_le_mul_right m hA6]
      rcases hxodd with hx2 | hxodd <;> omega
    · intro x hx hxp
      have hxI := Finset.mem_Ioo.mp hx
      let h := x-Q
      have hh : h ∈ L := by
        apply Finset.mem_toList.mpr
        apply Finset.mem_Ico.mpr
        dsimp [h]; omega
      obtain ⟨q,hq,hqg,hqA',hqd⟩ := hcover h hh
      have hqx : q ∣ x := by
        have hqm : q ∣ A*m := dvd_mul_of_dvd_left hqA' m
        have hsum := dvd_add hqm hqd
        have heq : A*m+(r+h)=x := by dsimp [h,Q]; omega
        simpa [heq] using hsum
      have hqle : q ≤ A := Nat.le_of_dvd hA hqA'
      have hqxlt : q < x := by omega
      have hqeq := hxp.eq_one_or_self_of_dvd q hqx
      have hq2 := hq.two_le
      omega
theorem OMA.solution : type_of% @OMA.S_oeis_a375009.main := by
  intro D
  constructor
  · intro n hn hmod
    apply gap_infinite D (4*n) (by omega) (by omega)
    omega
  · intro n hn hmod
    apply gap_infinite D (4*n+2) (by omega) (by omega)
    omega