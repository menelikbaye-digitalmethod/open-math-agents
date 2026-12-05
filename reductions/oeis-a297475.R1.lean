import OMAStatements.S_oeis_a297475

/-! Torlach Rush’s inverse-totient conjectures (OEIS A297475). Rush records the two endpoints.
The twice-odd totient class uses Coleman, Some remarks on Euler’s totient function,
arXiv:1207.4446, Theorem 6.1. We pair the remaining preimages at 2 and 3 and
identify their parity with a count at one third of the original totient. -/

namespace Rush
open OMA.S_oeis_a297475

theorem endpoints {k : ℕ} (hk : InSeq k) :
    let u := sInf (S k)
    u ∈ S k ∧ Odd u ∧ sSup (S k) = 2*u ∧ ∀ x ∈ S k, Odd x → x = u := by
  obtain ⟨hc,hdvd⟩ := hk
  have hf := Set.finite_of_ncard_pos (s:=S k) (by omega)
  have hn := Set.nonempty_of_ncard_ne_zero (s:=S k) (by omega)
  have lo := Nat.sInf_mem hn
  have hi := Nat.sSup_mem hn hf.bddAbove
  have hlt : sInf (S k) < sSup (S k) := by
    by_contra! hh
    have hsub : S k ⊆ {sInf (S k)} := by
      intro x hx
      have hi' := le_csSup hf.bddAbove hx
      have lo' := Nat.sInf_le hx
      exact Set.mem_singleton_iff.mpr (by omega)
    have h := Set.ncard_le_ncard hsub
    simp at h
    omega
  have hφ : (sInf (S k)).totient = (sSup (S k)).totient := lo.2.trans hi.2.symm
  have eq := (Nat.eq_or_eq_of_totient_eq_totient hdvd hφ).resolve_left (by omega)
  have hOdd : Odd (sInf (S k)) := by
    rcases Nat.even_or_odd (sInf (S k)) with h|h
    · exact False.elim ((Nat.ne_of_lt hlt) (h.eq_of_totient_eq_totient hdvd hφ))
    · exact h
  refine ⟨lo,hOdd,eq.symm,?_⟩
  intro x hx ho
  have h2 : 2*x ∈ S k := ⟨by have := hx.1; omega,(Nat.totient_two_mul_of_odd ho).trans hx.2⟩
  have hu := le_csSup hf.bddAbove h2
  have hl := Nat.sInf_le hx
  omega
end Rush

namespace Rush
open OMA.S_oeis_a297475
private theorem density_bound (b a : ℕ) : (b*a).totient ≤ b * a.totient := by
  induction b using Nat.recOnMul generalizing a with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p∣a
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul c d hc hd =>
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact (hc (d*a)).trans (Nat.mul_le_mul_left _ (hd a))

/-- If twice the least inverse is smaller than three times its totient,
the entire fiber consists of that odd inverse and its double. -/
theorem two_below_threshold {k : ℕ} (hk : InSeq k) (h : 2*sInf (S k)<3*k) :
    (S k).ncard = 2 := by
  obtain ⟨hu,ho,hm,unique⟩ := endpoints hk
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have no6 {z : ℕ} (hz : z∈S k) : ¬6∣z := by
    rintro ⟨b,rfl⟩
    have hphi := hz.2
    have le := density_bound b 6
    rw [Nat.mul_comm b 6,show Nat.totient 6=2 by decide,hphi] at le
    have max := le_csSup hf.bddAbove hz
    omega
  have no4 {z : ℕ} (hz : z∈S k) : ¬4∣z := by
    rintro ⟨b,rfl⟩
    have n6 := no6 hz
    have hp : ¬3∣(2*b) := by omega
    have hphi := hz.2
    have hh : (6*b).totient = (4*b).totient := by
      rw [show 6*b=3*(2*b) by omega,show 4*b=2*(2*b) by omega,
        Nat.totient_mul_of_prime_of_not_dvd (n:=2*b) (by decide : Nat.Prime 3) hp,
        Nat.totient_mul_of_prime_of_dvd (n:=2*b) Nat.prime_two (by omega)]
    exact no6 (show 6*b∈S k from ⟨by have := hz.1;omega,hh.trans hphi⟩) (by omega)
  apply Set.ncard_eq_two.mpr
  refine ⟨sInf (S k),2*sInf (S k),by have := hu.1;omega,?_⟩
  ext x; constructor
  · intro hx
    have h4 := no4 hx
    by_cases h2 : 2∣x
    · obtain ⟨b,rfl⟩ := h2
      have hbo : Odd b := by rw [Nat.odd_iff];omega
      have hb : b∈S k := ⟨by have := hx.1;omega,(Nat.totient_two_mul_of_odd hbo).symm.trans hx.2⟩
      rw [unique b hb hbo]
      simp
    · exact Or.inl (unique _ hx (by rw [Nat.odd_iff];omega))
  · rintro (rfl|hx)
    · exact hu
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨by have := hu.1;omega,(Nat.totient_two_mul_of_odd ho).trans hu.2⟩
end Rush

namespace Rush
open OMA.S_oeis_a297475

private def PairBase (k : ℕ) := {t : ℕ // ¬3∣t ∧ 4*t∈S k}

private theorem phi_pair (t : ℕ) (ht : ¬3 ∣ t) : (6*t).totient=(4*t).totient := by
  rw [show 6*t=3*(2*t) by omega,show 4*t=2*(2*t) by omega,
    Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) (by omega),
    Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega)]

private def pairMap (k : ℕ) (w : Bool × PairBase k) : {x : ℕ // x∈S k ∧ 2∣x} := by
  obtain ⟨i,t⟩ := w
  have hp := t.property.2.1
  cases i
  · exact ⟨4*t.val,t.property.2,by omega⟩
  · exact ⟨6*t.val,⟨by omega,(phi_pair _ t.property.1).trans t.property.2.2⟩,by omega⟩

private theorem pairMap_inj (k : ℕ) : Function.Injective (pairMap k) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ hh
  have := t.property.1; have := s.property.1
  have e := congrArg Subtype.val hh
  cases i <;> cases j <;> simp [pairMap] at e <;> first | congr 1; exact Subtype.ext (by omega) | omega

theorem odd_of_three {k : ℕ} (hk : InSeq k) (h3k : ¬3 ∣ k)
    (h3 : 3∣sInf (S k)) : Odd (S k).ncard := by
  classical
  have ⟨hm,ho,_,unique⟩ := endpoints hk
  let E : Set ℕ := {x | x∈S k ∧ 2∣x}
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have ef : E.Finite := hf.subset fun _ hx => hx.1
  have nu : sInf (S k) ∉ E := by
    intro h; have hd := h.2;rw [Nat.odd_iff] at ho; omega
  have split : S k = insert (sInf (S k)) E := by
    ext x; constructor
    · intro hx
      rcases Nat.even_or_odd x with h|h
      · exact Or.inr ⟨hx,by rw [Nat.even_iff] at h;omega⟩
      · exact Or.inl (unique x hx h)
    · rintro (rfl|h)
      · exact hm
      · exact h.1
  have onto : Function.Surjective (pairMap k) := by
    rintro ⟨x,hx,he⟩
    have hp := hx.1; have hφ := hx.2
    by_cases ha : 3∣x
    · have h9 : ¬9∣x := by
        intro hy
        have w := Nat.totient_dvd_of_dvd hy
        rw [show Nat.totient 9 = 6 by decide,hφ] at w
        omega
      let t := x/6
      have e : 6*t=x := by dsimp [t];omega
      have ht : ¬3∣t := by omega
      have hh : 4*t∈S k := ⟨by omega,(phi_pair _ ht).symm.trans (e ▸ hφ)⟩
      exact ⟨⟨true,⟨t,ht,hh⟩⟩,Subtype.ext e⟩
    · have h4 : 4∣x := by
        by_contra! h
        obtain ⟨b,rfl⟩ := he
        have hb : Odd b := by rw [Nat.odd_iff];omega
        have hh : b∈S k := ⟨by omega,(Nat.totient_two_mul_of_odd hb).symm.trans hφ⟩
        have := unique _ hh hb
        omega
      obtain ⟨t,rfl⟩ := h4
      exact ⟨⟨false,⟨t,by omega,hx⟩⟩,rfl⟩
  have eqv : (Bool × PairBase k) ≃ E := Equiv.ofBijective (pairMap k) ⟨pairMap_inj _,onto⟩
  have cardE : E.ncard=2*Nat.card (PairBase k) := by
    rw [←Nat.card_coe_set_eq,←Nat.card_congr eqv,Nat.card_prod]
    simp
  rw [split,Set.ncard_insert_of_notMem nu ef,cardE,Nat.odd_iff]
  omega
end Rush

namespace Rush
open OMA.S_oeis_a297475
private abbrev unit15 (z : ℕ) : Prop := ¬3 ∣ z ∧ ¬5 ∣ z

private theorem phi2e (z : ℕ) (hz : 2 ∣ z) : (2*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_dvd (by decide) hz
private theorem phi3 (z : ℕ) (hz : ¬3 ∣ z) : (3*z).totient = 2*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi5 (z : ℕ) (hz : ¬5 ∣ z) : (5*z).totient = 4*z.totient :=
  Nat.totient_mul_of_prime_of_not_dvd (by decide) hz
private theorem phi4e (z : ℕ) (hz : 2 ∣ z) : (4*z).totient = 4*z.totient := by
  rw [show 4*z=2*(2*z) by omega,phi2e _ (by omega),phi2e _ hz];omega
private theorem phi8e (z : ℕ) (hz : 2 ∣ z) : (8*z).totient = 8*z.totient := by
  rw [show 8*z=2*(4*z) by omega,phi2e _ (by omega),phi4e _ hz];omega
private theorem phi15 (z : ℕ) (hu : unit15 z) : (15*z).totient = 8*z.totient := by
  obtain ⟨a,b⟩ := hu
  rw [show 15*z=3*(5*z) by omega,phi3 _ (by omega),phi5 _ b];omega

private theorem squarefree35 {k x : ℕ} (hk : unit15 k) (hx : x∈S k) :
    ¬9 ∣ x ∧ ¬25 ∣ x := by
  obtain ⟨h3,h5⟩ := hk
  have hf := hx.2
  constructor
  · intro h
    have dv := Nat.totient_dvd_of_dvd h
    rw [show Nat.totient 9 = 6 by decide,hf] at dv
    omega
  · intro h
    have dv := Nat.totient_dvd_of_dvd h
    rw [show Nat.totient 25 = 20 by decide,hf] at dv
    omega

theorem three_of_five {k : ℕ} (hk : InSeq k) (h5k : ¬5 ∣ k) (h5 : 5 ∣ sInf (S k)) :
    3 ∣ sInf (S k) := by
  let u := sInf (S k)
  obtain ⟨hu,ho,hmax,_⟩ := endpoints hk
  obtain ⟨b,hb⟩ := h5
  have hφ : (5*b).totient=k := hb ▸ hu.2
  have hb0 : 0 < b := by have := hu.1;omega
  have hbo : Odd b := by rw [Nat.odd_iff] at ho ⊢; omega
  have h5b : ¬5 ∣ b := by
    intro h
    have hf := Nat.totient_mul_of_prime_of_dvd (p:=5) (by decide) h
    omega
  by_contra! h
  have h3b : ¬3∣b := by omega
  have hφ4 : (4*b).totient=2*b.totient := by
    rw [show 4*b=2*(2*b) by omega, phi2e _ (by omega),Nat.totient_two_mul_of_odd hbo]
  have hφ12 : (12*b).totient=k := by
    rw [show 12*b=3*(4*b) by omega,phi3 _ (by omega),hφ4]
    rw [phi5 b h5b] at hφ;omega
  have hle := le_csSup ((Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)).bddAbove)
    (show 12*b∈S k from ⟨by omega,hφ12⟩)
  omega

private theorem root_dvd {k z : ℕ} (hk : InSeq k) (h3 : 3 ∣ sInf (S k))
    (h5 : 5 ∣ sInf (S k)) (hz : z∈S k) (he : 2 ∣ z) (hu : unit15 z) :
    16 ∣ z := by
  have ⟨_,_,_,unique⟩ := endpoints hk
  have ⟨hz0,hφ⟩ := hz
  have ⟨h3z,h5z⟩ := hu
  by_contra! h16
  by_cases h4 : 4 ∣ z
  · by_cases h8 : 8 ∣ z
    · obtain ⟨b,rfl⟩ := h8
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (8*b).totient=4*b.totient := by
        rw [show 8*b=4*(2*b) by omega,phi4e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 5*b ∈ S k := ⟨by omega,by rw [phi5 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
    · obtain ⟨b,rfl⟩ := h4
      have ho : Odd b := by rw [Nat.odd_iff]; omega
      have hh : (4*b).totient=2*b.totient := by
        rw [show 4*b=2*(2*b) by omega,phi2e _ (by omega),Nat.totient_two_mul_of_odd ho]
      have hx : 3*b ∈ S k := ⟨by omega,by rw [phi3 _ (by omega)];omega⟩
      have := unique _ hx (by rw [Nat.odd_iff] at ho ⊢; omega)
      omega
  · obtain ⟨b,rfl⟩ := he
    have ho : Odd b := by rw [Nat.odd_iff]; omega
    have hx : b∈S k := ⟨by omega, (Nat.totient_two_mul_of_odd ho).symm.trans hφ⟩
    have := unique _ hx ho
    omega

private def scale (i : Fin 4) : ℕ := ![16,24,20,30] i

private theorem scaled_phi (t : ℕ) (hu : unit15 t) (i : Fin 4) :
    (scale i*t).totient = (16*t).totient := by
  obtain ⟨ha,hb⟩ := hu
  have h16 : (16*t).totient = 8*(2*t).totient := by
    rw [show 16*t=8*(2*t) by omega, phi8e _ (by omega)]
  fin_cases i
  · rfl
  · change (24*t).totient=_
    rw [show 24*t=3*(4*(2*t)) by omega,phi3 _ (by omega),phi4e _ (by omega),h16];omega
  · change (20*t).totient=_
    rw [show 20*t=5*(2*(2*t)) by omega,phi5 _ (by omega),phi2e _ (by omega),h16];omega
  · change (30*t).totient=_
    rw [show 30*t=15*(2*t) by omega,phi15 _ ⟨by omega,by omega⟩,h16]

private theorem partition {k x : ℕ} (hk : InSeq k) (hu : unit15 k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) (hx : x∈S k) (he : 2∣x) :
    ∃ (i : Fin 4) (t : ℕ), unit15 t ∧ scale i*t=x := by
  have ⟨h9,h25⟩ := squarefree35 hu hx
  have ⟨hx0,hxφ⟩ := hx
  by_cases a : 3∣x <;> by_cases b : 5∣x
  · exact ⟨3,x/30,⟨by omega,by omega⟩,show 30*(x/30)=x by omega⟩
  · obtain ⟨z, rfl⟩ := a
    have u : unit15 (2*z) := ⟨by omega,by omega⟩
    have hf : (2*z).totient=k := by
      rw [phi2e _ (by omega)];rw [phi3 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 2*z ∈ S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨1,z/8,⟨by omega,by omega⟩,show 24*(z/8)=3*z by omega⟩
  · obtain ⟨z,rfl⟩ := b
    have u : unit15 (4*z) := ⟨by omega,by omega⟩
    have hf : (4*z).totient=k := by
      rw [phi4e _ (by omega)];rw [phi5 _ (by omega)] at hxφ; exact hxφ
    have dv := root_dvd hk h3 h5 (show 4*z∈S k from ⟨by omega,hf⟩) (by omega) u
    exact ⟨2,z/4,⟨by omega,by omega⟩,show 20*(z/4)=5*z by omega⟩
  · have dv := root_dvd hk h3 h5 hx he ⟨a,b⟩
    exact ⟨0,x/16,⟨by omega,by omega⟩,show 16*(x/16)=x by omega⟩

private def Base (k : ℕ) := {t : ℕ // unit15 t ∧ 16*t∈S k}

private def fromBlock (k : ℕ) (v : Fin 4 × Base k) : {x : ℕ // x∈S k ∧ 2∣x} :=
  by
    rcases v with ⟨i,t⟩
    have hp := t.property.2.1
    have ht : 0<t.val := by omega
    refine ⟨scale i*t.val, ⟨?_, (scaled_phi _ t.property.1 i).trans t.property.2.2⟩,?_⟩
    · fin_cases i <;> norm_num [scale] <;> omega
    · fin_cases i <;> norm_num [scale] <;> omega

private theorem fromBlock_inj (k : ℕ) : Function.Injective (fromBlock k) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ he
  have eq : scale i*t.val=scale j*s.val := congrArg Subtype.val he
  have ⟨t3,t5⟩ := t.property.1
  have ⟨s3,s5⟩ := s.property.1
  have ij : i=j := by
    fin_cases i <;> fin_cases j <;> norm_num [scale] at * <;> omega
  subst j
  have ht : t.val=s.val := by fin_cases i <;> norm_num [scale] at eq <;> omega
  rw [Subtype.ext ht]

private theorem fromBlock_surj {k : ℕ} (hk : InSeq k) (hu : unit15 k)
    (h3 : 3 ∣ sInf (S k)) (h5 : 5 ∣ sInf (S k)) : Function.Surjective (fromBlock k) := by
  rintro ⟨x,hx,he⟩
  obtain ⟨i,t,ht,rfl⟩ := partition hk hu h3 h5 hx he
  have hp : 0<16*t := by
    have h := hx.1
    by_contra! hh; have t0 : t=0 := by omega
    simp [t0] at h
  exact ⟨⟨i,⟨t,ht,hp,(scaled_phi _ ht i).symm.trans hx.2⟩⟩,rfl⟩


/-- Rush's mod-four conclusion for every totient coprime to fifteen. -/
theorem mod_four {k : ℕ} (hk : InSeq k) (h3k : ¬3∣k) (h5k : ¬5∣k)
    (h5 : 5∣sInf (S k)) : (S k).ncard % 4 = 1 := by
  classical
  have ⟨hm,ho,_,unique⟩ := endpoints hk
  let E : Set ℕ := {x | x∈S k ∧ 2∣x}
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have ef : E.Finite := hf.subset fun _ hx => hx.1
  have nu : sInf (S k) ∉ E := by
    intro h
    have hd := h.2
    rw [Nat.odd_iff] at ho
    omega
  have split : S k = insert (sInf (S k)) E := by
    ext x; constructor
    · intro hx
      rcases Nat.even_or_odd x with h|h
      · exact Or.inr ⟨hx,by rw [Nat.even_iff] at h; omega⟩
      · exact Or.inl (unique x hx h)
    · rintro (rfl|h)
      · exact hm
      · exact h.1
  have eqv : (Fin 4 × Base k) ≃ E := Equiv.ofBijective (fromBlock k)
    ⟨fromBlock_inj k,fromBlock_surj hk ⟨h3k,h5k⟩ (three_of_five hk h5k h5) h5⟩
  have cardE : E.ncard=4*Nat.card (Base k) := by
    rw [← Nat.card_coe_set_eq]
    rw [←Nat.card_congr eqv,Nat.card_prod,Nat.card_fin]
  rw [split, Set.ncard_insert_of_notMem nu ef,cardE]
  omega

end Rush


namespace Rush
open OMA.S_oeis_a297475

private theorem six_density (b : ℕ) : (6*b).totient ≤ 2*b := by
  have bound (c a : ℕ) : (c*a).totient ≤ c*a.totient := by
    induction c using Nat.recOnMul generalizing a with
    | zero => simp
    | one => simp
    | prime p hp =>
      by_cases hd : p∣a
      · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
        exact Nat.mul_le_mul_right _ (by omega)
    | mul c d hc hd =>
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact (hc _).trans (Nat.mul_le_mul_left _ (hd _))
  simpa only [Nat.mul_comm b 6,show Nat.totient 6=2 by decide,Nat.mul_comm b 2] using bound b 6

/-- At the threshold all fibers consist of the two endpoints, except for phi inverse of two. -/
theorem equality_fiber {k : ℕ} (hk : InSeq k) (eq : 2*sInf (S k)=3*k) :
    (S k={sInf (S k),2*sInf (S k)}) ∨ (k=2 ∧ S k={3,4,6}) := by
  classical
  let u := sInf (S k)
  obtain ⟨hu,ho,hmax,unique⟩ := endpoints hk
  have pos := hu.1
  have hf := Set.finite_of_ncard_pos (s:=S k) (by have := hk.1;omega)
  have six {x : ℕ} (hx : x∈S k) (dv : 6∣x) : x=2*u := by
    obtain ⟨b,rfl⟩ := dv
    have hle := six_density b
    rw [hx.2] at hle
    have hmx := le_csSup hf.bddAbove hx
    dsimp [u]
    omega
  have limits (x : ℕ) (hx : x∈S k) : x=u ∨ x=2*u ∨ (k=2 ∧ u=3 ∧ x=4) := by
    by_cases od : Odd x
    · exact Or.inl (unique x hx od)
    by_cases dv : 6∣x
    · exact Or.inr (Or.inl (six hx dv))
    by_cases q4 : 4∣x
    · obtain ⟨b,rfl⟩ := q4
      have h3 : ¬3∣b := by omega
      have same : (6*b).totient=(4*b).totient := by
        rw [show 6*b=3*(2*b) by omega,show 4*b=2*(2*b) by omega,
          Nat.totient_mul_of_prime_of_not_dvd (n:=2*b) (by decide : Nat.Prime 3) (by omega),
          Nat.totient_mul_of_prime_of_dvd (n:=2*b) Nat.prime_two (by omega)]
      have p := hx.1
      have hh := six (show 6*b∈S k from ⟨by omega,same.trans hx.2⟩) (by omega)
      have ub : sInf (S k)=3*b := by dsimp [u] at hh;omega
      have hphi := hu.2
      rw [ub,Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) h3] at hphi
      have b1 : b=1 := by
        by_contra! ne
        have := Nat.totient_lt b (by omega)
        omega
      exact Or.inr (Or.inr ⟨by omega,by dsimp [u];omega,by omega⟩)
    · rw [Nat.odd_iff] at od
      have e : x=2*(x/2) := by omega
      have hob : Odd (x/2) := by rw [Nat.odd_iff];omega
      have hphi := Nat.totient_two_mul_of_odd hob
      rw [←e,hx.2] at hphi
      have mem : x/2∈S k := ⟨by have := hx.1;omega,hphi.symm⟩
      have := unique _ mem hob
      right;left; dsimp [u];omega
  have twice : 2*u ∈ S k := ⟨by dsimp [u];omega,(Nat.totient_two_mul_of_odd ho).trans hu.2⟩
  by_cases two : k=2
  · subst k
    have u3 : u=3 := by dsimp [u];omega
    right
    refine ⟨rfl,Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have l := limits _ hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · intro x hx
      rcases hx with rfl|rfl|hx
      · exact ⟨by decide,by decide⟩
      · exact ⟨by decide,by decide⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x;exact ⟨by decide,by decide⟩
  · left
    ext x
    constructor
    · intro hx
      rcases limits _ hx with h|h|⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (two h).elim
    · rintro (rfl|h)
      · exact hu
      · rw [Set.mem_singleton_iff] at h
        exact h ▸ twice
end Rush

namespace Rush
open OMA.S_oeis_a297475

theorem two_or_odd_on_boundary {k : ℕ} (hk : InSeq k) (eq : 2*sInf (S k)=3*k) :
    (S k).ncard=2 ∨ Odd (S k).ncard := by
  rcases equality_fiber hk eq with pair | ⟨rfl,triple⟩
  · have hp := (endpoints hk).1.1
    have neq : sInf (S k) ≠ 2*sInf (S k) := by omega
    exact Or.inl (Set.ncard_eq_two.mpr ⟨_,_,neq,pair⟩)
  · right
    rw [triple]
    simp [Set.ncard_insert_of_notMem,Nat.odd_iff]

theorem mod_four_on_boundary {k : ℕ} (hk : InSeq k) (eq : 2*sInf (S k)=3*k)
    (hu : 5 ∣ sInf (S k)) (hc : (S k).ncard≠2) : (S k).ncard%4=1 := by
  exfalso
  rcases equality_fiber hk eq with pair | ⟨rfl,_⟩
  · have hp := (endpoints hk).1.1
    exact hc (Set.ncard_eq_two.mpr ⟨_,_,by omega,pair⟩)
  · omega
end Rush

namespace Rush
open OMA.S_oeis_a297475

/-- Coleman's Theorem 6.1 (arXiv:1207.4446), applied to the unique odd inverse.
The same elementary divisibility argument includes the values zero and one. -/
theorem only_pair_of_four_not_dvd {k : ℕ} (hk : InSeq k) (ne : k≠2) (cap : ¬4∣k) :
    S k = {sInf (S k), 2*sInf (S k)} := by
  obtain ⟨hu,ho,_,unique⟩ := endpoints hk
  have no4 {x} (hx : x∈S k) : ¬4∣x := by
    rintro ⟨b,rfl⟩
    have pos := hx.1
    have val := hx.2
    by_cases even : 2∣b
    · have dv : 8∣4*b := by omega
      have h := Nat.totient_dvd_of_dvd dv
      rw [show (8:ℕ).totient=4 by decide,val] at h
      exact cap h
    · have cop : (4:ℕ).Coprime b := by
        rw [show 4=2^2 by decide, Nat.coprime_pow_left_iff (by decide : 0<2)]
        exact (Nat.prime_two.coprime_iff_not_dvd).mpr even
      rw [Nat.totient_mul cop,show (4:ℕ).totient=2 by decide] at val
      by_cases big : 2<b
      · have dv := Nat.totient_even big
        rw [Nat.even_iff] at dv
        omega
      · have e : b=1 := by omega
        rw [e,Nat.totient_one] at val
        omega
  ext x
  constructor
  · intro hx
    by_cases par : Odd x
    · exact Or.inl (unique _ hx par)
    · rw [Nat.odd_iff] at par
      have ee : x=2*(x/2) := by omega
      have od : Odd (x/2) := by have := no4 hx;rw [Nat.odd_iff];omega
      have val := Nat.totient_two_mul_of_odd od
      rw [←ee,hx.2] at val
      have least := unique (x/2) (show x/2∈S k from ⟨by have:=hx.1;omega,val.symm⟩) od
      right; change x=2*sInf (S k);omega
  · rintro (rfl|h)
    · exact hu
    · rw [Set.mem_singleton_iff] at h
      exact h ▸ ⟨by have:=hu.1;omega,(Nat.totient_two_mul_of_odd ho).trans hu.2⟩
end Rush

namespace Rush
open OMA.S_oeis_a297475
private theorem s_bound (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2 ∣ n → n ≤ n.totient^2) := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    have build (r : ℕ) (le : p≤r^2) (eq : (p*a).totient=r*a.totient) :
        p*a ≤ 2*(p*a).totient^2 ∧ (¬2∣p*a → p*a ≤ (p*a).totient^2) := by
      rw [eq]
      constructor
      · have h := Nat.mul_le_mul le ih.1
        nlinarith only [h]
      · intro odd
        have h := Nat.mul_le_mul le (ih.2 (fun hd => odd (dvd_mul_of_dvd_right hd _)))
        nlinarith only [h]
    by_cases div : p∣a
    · exact build p (by nlinarith only [hp.two_le]) (Nat.totient_mul_of_prime_of_dvd hp div)
    by_cases two : p=2
    · subst p
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two div]
      simp;exact ih.2 div
    · apply build (p-1) _ (Nat.totient_mul_of_prime_of_not_dvd hp div)
      obtain ⟨t,rfl⟩ : ∃ t, p=t+3 := ⟨p-3,by have:=hp.two_le;omega⟩
      rw [show t+3-1=t+2 by omega]
      nlinarith
theorem finite_fiber (k : ℕ) : (S k).Finite := by
  apply (Set.finite_Iic (2*k^2)).subset
  intro x hx
  exact hx.2 ▸ (s_bound x).1
end Rush

namespace Rush
open OMA.S_oeis_a297475
private abbrev O3 (k : ℕ) := {x : ℕ // x∈S k ∧ Odd x ∧ 3∣x}
private abbrev E18 (k : ℕ) := {x : ℕ // x∈S k ∧ 18∣x}
private abbrev O0 (k : ℕ) := {x : ℕ // x∈S k ∧ Odd x ∧ ¬3∣x}
private abbrev B4 (k : ℕ) := {x : ℕ // 4*x∈S k ∧ ¬3∣x}
private abbrev Modes (k : ℕ) := O3 k ⊕ E18 k ⊕ (Bool × O0 k) ⊕ (Bool × B4 k)
private theorem exchange (t : ℕ) (h : ¬3∣t) : (6*t).totient=(4*t).totient := by
  rw [show 6*t=3*(2*t) by omega,show 4*t=2*(2*t) by omega,
      Nat.totient_mul_of_prime_of_not_dvd (n:=2*t) (by decide : Nat.Prime 3) (by omega),
      Nat.totient_mul_of_prime_of_dvd (n:=2*t) Nat.prime_two (by omega)]
private def enter {k : ℕ} : Modes k → ↥(S k)
  | .inl x => ⟨x.val,x.property.1⟩
  | .inr (.inl x) => ⟨x.val,x.property.1⟩
  | .inr (.inr (.inl (false,x))) => ⟨x.val,x.property.1⟩
  | .inr (.inr (.inl (true,x))) =>
      ⟨2*x.val,by have := x.property.1.1;exact ⟨by omega,(Nat.totient_two_mul_of_odd x.property.2.1).trans x.property.1.2⟩⟩
  | .inr (.inr (.inr (false,t))) => ⟨4*t.val,t.property.1⟩
  | .inr (.inr (.inr (true,t))) =>
      ⟨6*t.val,by have := t.property.1.1;exact ⟨by omega,(exchange _ t.property.2).trans t.property.1.2⟩⟩
private theorem enter_inj (k : ℕ) : Function.Injective (enter (k:=k)) := by
  rintro (⟨a,ua,sa⟩|⟨a,ua,sa⟩|⟨i,⟨a,ua,sa⟩⟩|⟨i,⟨a,ua,sa⟩⟩)
    (⟨b,ub,sb⟩|⟨b,ub,sb⟩|⟨j,⟨b,ub,sb⟩⟩|⟨j,⟨b,ub,sb⟩⟩) he <;>
    try cases i
  all_goals try cases j
  all_goals
    have h := congrArg Subtype.val he
    simp only [enter] at h
    try simp only [Nat.odd_iff] at sa sb
    first
    | omega
    | have eq : a=b := by omega
      cases eq
      rfl
private theorem enter_surj (k : ℕ) : Function.Surjective (enter (k:=k)) := by
  rintro ⟨x,hx⟩
  have pos := hx.1
  by_cases odd : Odd x
  · by_cases d : 3∣x
    · exact ⟨.inl ⟨x,hx,odd,d⟩,rfl⟩
    · exact ⟨.inr (.inr (.inl (false,⟨x,hx,odd,d⟩))),rfl⟩
  have even : 2∣x := by rw [Nat.odd_iff] at odd;omega
  by_cases q : 18∣x
  · exact ⟨.inr (.inl ⟨x,hx,q⟩),rfl⟩
  by_cases d : 3∣x
  · let t := x/6
    have eq : 6*t=x := by dsimp [t];omega
    have u : ¬3∣t := by omega
    have hx4 : 4*t∈S k := ⟨by omega,(exchange _ u).symm.trans (eq ▸ hx.2)⟩
    exact ⟨.inr (.inr (.inr (true,⟨t,hx4,u⟩))),Subtype.ext eq⟩
  by_cases d4 : 4∣x
  · obtain ⟨t,rfl⟩ := d4
    exact ⟨.inr (.inr (.inr (false,⟨t,hx,by omega⟩))),rfl⟩
  obtain ⟨t,rfl⟩ := even
  have o : Odd t := by rw [Nat.odd_iff];omega
  have ht : t∈S k := ⟨by omega,(Nat.totient_two_mul_of_odd o).symm.trans hx.2⟩
  exact ⟨.inr (.inr (.inl (true,⟨t,ht,o,by omega⟩))),rfl⟩

/-- Every positive totient fiber, without a condition on the endpoints. -/
theorem fiber_parity (k : ℕ) : (S k).ncard % 2 =
    (({x : ℕ | x∈S k ∧ Odd x ∧ 3∣x} : Set ℕ).ncard +
     ({x : ℕ | x∈S k ∧ 18∣x} : Set ℕ).ncard) % 2 := by
  classical
  let := (finite_fiber k).fintype
  let e := Equiv.ofBijective _ ⟨enter_inj k,enter_surj k⟩
  let : Finite (Modes k) := Finite.of_equiv _ e.symm
  have a : Finite (O3 k) := Finite.of_injective (fun x : O3 k => (Sum.inl x : Modes k)) Sum.inl_injective
  have b : Finite (E18 k) := Finite.of_injective (fun x : E18 k => (.inr (.inl x) : Modes k))
      (by intro x y h; simpa using h)
  have c : Finite (O0 k) := Finite.of_injective (fun x : O0 k => (.inr (.inr (.inl (true,x))) : Modes k)) (by intro x y h;simpa using h)
  have d : Finite (B4 k) := Finite.of_injective (fun x : B4 k => (.inr (.inr (.inr (true,x))) : Modes k)) (by intro x y h;simpa using h)
  let := a; let := b; let := c; let := d
  have h := Nat.card_congr e
  change Nat.card (Modes k)=Nat.card ↥(S k) at h
  rw [show Nat.card (Modes k)=_ from Nat.card_sum] at h
  simp only [Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at h
  change Nat.card ↥(S k) % 2 = (Nat.card (O3 k) + Nat.card (E18 k)) % 2
  omega
end Rush

namespace Rush
open OMA.S_oeis_a297475
theorem fiber_parity_of_endpoints {k : ℕ} (hk : InSeq k) :
    (S k).ncard % 2 = ((if 3∣sInf (S k) then 1 else 0) +
      ({x : ℕ | x∈S k ∧ 18∣x} : Set ℕ).ncard) % 2 := by
  classical
  rw [fiber_parity]
  obtain ⟨hu,ho,_,uq⟩ := endpoints hk
  by_cases div : 3∣sInf (S k)
  · have eq : {x : ℕ | x∈S k ∧ Odd x ∧ 3∣x} = {sInf (S k)} := by
      ext x
      constructor
      · rintro ⟨a,b,_⟩; exact uq _ a b
      · rintro rfl; exact ⟨hu,ho,div⟩
    simp [eq,div]
  · have eq : {x : ℕ | x∈S k ∧ Odd x ∧ 3∣x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨a,b,c⟩
      exact div ((uq x a b) ▸ c)
    simp [eq,div]
end Rush

namespace Rush
open OMA.S_oeis_a297475
/-- Dividing by 3 identifies the unpaired even contributions with an inverse-totient
fiber at the strictly smaller target k/3 whenever 3 divides the positive target k. -/
theorem unpaired_descent (k : ℕ) :
    ({x : ℕ | x∈S k ∧ 18∣x} : Set ℕ).ncard =
      if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0 := by
  classical
  have dec {x : ℕ} (h : 18∣x) : 3*(x/3)=x ∧ 6∣(x/3) ∧ x.totient=3*(x/3).totient := by
    have e : 3*(x/3)=x := by omega
    exact ⟨e,by omega, (congrArg Nat.totient e).symm.trans (Nat.totient_mul_of_prime_of_dvd (n:=x/3) (by decide : Nat.Prime 3) (by omega))⟩
  split_ifs with dv
  · let A := {x : ℕ | x∈S k ∧ 18∣x}
    let B := {y : ℕ | y∈S (k/3) ∧ 6∣y}
    let e : A ≃ B := {
      toFun := fun x => ⟨x.val/3,by
        obtain ⟨hx,hd⟩ := x.property
        obtain ⟨eq,d,f⟩ := dec hd
        have pos := hx.1;have v := hx.2
        exact ⟨⟨by omega,by omega⟩,d⟩⟩
      invFun := fun y => ⟨3*y.val,by
        obtain ⟨hy,hd⟩ := y.property
        have pos := hy.1
        have eq := Nat.totient_mul_of_prime_of_dvd (n:=y.val) (by decide : Nat.Prime 3) (by omega)
        rw [hy.2] at eq
        exact ⟨⟨by omega,by omega⟩,by omega⟩⟩
      left_inv := fun x => Subtype.ext (dec x.property.2).1
      right_inv := fun y => Subtype.ext (by change 3*y.val/3=y.val;omega) }
    exact Nat.card_congr e
  · have empty : {x : ℕ | x∈S k ∧ 18∣x}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hd⟩
      have e := (dec hd).2.2
      have v := hx.2
      omega
    simp [empty]
theorem parity_descent {k : ℕ} (hk : InSeq k) :
    (S k).ncard % 2 = ((if 3∣sInf (S k) then 1 else 0) +
      (if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0)) % 2 := by
  rw [fiber_parity_of_endpoints hk,unpaired_descent]
end Rush

namespace Rush
open OMA.S_oeis_a297475
private theorem two_min (hk : InSeq 2) : sInf (S 2)=3 := by
  have lo := (endpoints hk).1
  have upper := Nat.sInf_le (show 3∈S 2 from ⟨by decide,by decide⟩)
  have pos := lo.1
  have val := lo.2
  by_contra! neq
  have choices : sInf (S 2)=1 ∨ sInf (S 2)=2 := by omega
  rcases choices with h|h <;> rw [h] at val <;> norm_num at val

/-- At every totient left after the boundary and the twice-odd case, the parity
residue counts only multiples of six in the smaller fiber at k/3. The mod-four residual has the same strict cutoff. -/
theorem strict_residual
    (h1 : ∀ k : ℕ, InSeq k → 3*k < 2*sInf (S k) → 4∣k →
      (3∣k ∨ ¬3∣sInf (S k)) →
      (S k).ncard=2 ∨ ((if 3∣sInf (S k) then 1 else 0) +
        (if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0))%2=1)
    (h2 : ∀ k : ℕ, InSeq k → 3*k < 2*sInf (S k) → 4∣k →
      (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1) :
    (∀ k : ℕ, InSeq k → (S k).ncard = 2 ∨ Odd (S k).ncard) ∧
    (∀ k : ℕ, InSeq k → 5 ∣ sInf (S k) → 5 ∣ sSup (S k) → (S k).ncard ≠ 2 → (S k).ncard % 4 = 1) := by
  have outside {k : ℕ} (hk : InSeq k) (hn : k≠2) (nd : ¬4∣k) : (S k).ncard=2 := by
    have hp := (endpoints hk).1.1
    exact Set.ncard_eq_two.mpr ⟨_,_,by omega,only_pair_of_four_not_dvd hk hn nd⟩
  constructor
  · intro k hk
    rcases lt_trichotomy (2*sInf (S k)) (3*k) with low|eq|high
    · exact Or.inl (two_below_threshold hk low)
    · exact two_or_odd_on_boundary hk eq
    by_cases four : 4∣k
    · by_cases H : 3∣k ∨ ¬3∣sInf (S k)
      · rw [Nat.odd_iff,parity_descent hk]
        exact h1 k hk high four H
      · push Not at H
        exact Or.inr (odd_of_three hk H.1 H.2)
    · apply Or.inl
      apply outside hk _ four
      rintro rfl
      rw [two_min hk] at high
      omega
  · intro k hk hu _ hc
    rcases lt_trichotomy (2*sInf (S k)) (3*k) with low|eq|high
    · exact (hc (two_below_threshold hk low)).elim
    · exact mod_four_on_boundary hk eq hu hc
    by_cases four : 4∣k
    · by_cases H : 3∣k ∨ 5∣k
      · exact h2 k hk high four H hu hc
      · push Not at H
        exact mod_four hk H.1 H.2 hu
    · exfalso
      apply hc
      apply outside hk _ four
      rintro rfl
      rw [two_min hk] at high
      omega
end Rush

namespace OMA.R_oeis_a297475_R1
open OMA.S_oeis_a297475

/-- Residual parity at a smaller totient for the remaining multiples of four. -/
def H1 : Prop :=
  ∀ k : ℕ, InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ ¬3∣sInf (S k)) →
    (S k).ncard=2 ∨ ((if 3∣sInf (S k) then 1 else 0) +
      (if 3∣k then ({y : ℕ | y∈S (k/3) ∧ 6∣y} : Set ℕ).ncard else 0))%2=1

/-- Residual mod-four question with the strict threshold and the necessary factor four. -/
def H2 : Prop :=
  ∀ k : ℕ, InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297475.main := Rush.strict_residual
end OMA.R_oeis_a297475_R1
