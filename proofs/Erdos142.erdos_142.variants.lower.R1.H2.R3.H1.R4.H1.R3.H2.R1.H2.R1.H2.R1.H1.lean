import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1_H2_R1

/-! A finite short-shift second moment which forces a density increment on a fixed-length window. -/

open scoped BigOperators
open Finset

namespace OMA.Erdos142LocalWindows

private theorem square_as_pairs (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (I.filter P).card^2 = ∑ i ∈ I, ∑ j ∈ I, if P i ∧ P j then 1 else 0 := by
  calc
    _ = ∑ _i ∈ I.filter P, (I.filter P).card := by simp [pow_two]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i
      · simp only [h,if_true,true_and]
        rw [Finset.card_eq_sum_ones,Finset.sum_filter]
      · simp [h]

/-- Only correlations inside the inner set T are charged. Every permitted translate of the window is tested. -/
theorem window_shift_increment {N q L : ℕ} {S T : Finset ℕ} {c : ℝ}
    (hq : 0<q) (hl : 0<L) (hfit : q*L≤N) (hc : 0≤c) (hsub : T⊆S)
    (inner : ∀ x∈T, q*L≤x ∧ x+q*L≤N)
    (rich : (1+c)*(S.card:ℝ)^2*(L:ℝ)^2/N <
      ((∑ i ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 L,
        (T.filter (fun x => x+q*(max i j-min i j)∈T)).card : ℕ):ℝ)) :
    ∃ a ≤ N-q*L, (∀ j ∈ Finset.Icc 1 L, a+q*j ∈ Finset.Icc 1 N) ∧
      (1+c)*((S.card:ℝ)/N)*L <
        (((Finset.Icc 1 L).filter (fun j => a+q*j∈S)).card:ℝ) := by
  classical
  let I := Finset.Icc 1 L
  let A := Finset.range (N-q*L+1)
  let C (a : ℕ) := I.filter (fun i => a+q*i∈S)
  let G (i j : ℕ) := T.filter (fun x => x+q*(max i j-min i j)∈T)
  let D := (1+c)*((S.card:ℝ)/N)
  have hD : 0≤D := by dsimp [D]; positivity
  have hIc : I.card=L := by simp [I,Nat.card_Icc]
  have map_count {i j : ℕ} (hi : i∈I) (hj : j∈I) :
      (G i j).card ≤ (A.filter (fun a => a+q*i∈S ∧ a+q*j∈S)).card := by
    have hml : min i j ≤ L := (Nat.min_le_left ..).trans (Finset.mem_Icc.mp hi).2
    have hqmin := Nat.mul_le_mul_left q hml
    have minmax : min i j ≤ max i j := (Nat.min_le_left ..).trans (Nat.le_max_left ..)
    apply Finset.card_le_card_of_injOn (fun x => x-q*(min i j))
    · intro x hx
      obtain ⟨hxT,hend⟩ := Finset.mem_filter.mp (show x∈G i j from hx)
      obtain ⟨hleft,hright⟩ := inner x hxT
      have x0 : x-q*(min i j)+q*(min i j)=x := Nat.sub_add_cancel (hqmin.trans hleft)
      have xx : x-q*(min i j)+q*(max i j)=x+q*(max i j-min i j) := by
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left q minmax
        omega
      have hits : x-q*(min i j)+q*(min i j)∈S ∧ x-q*(min i j)+q*(max i j)∈S :=
        ⟨x0.symm ▸ hsub hxT,xx.symm ▸ hsub hend⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (show x-q*(min i j)<N-q*L+1 by omega),?_⟩
      rcases le_total i j with hij|hji
      · simpa [min_eq_left hij,max_eq_right hij] using hits
      · simpa [min_eq_right hji,max_eq_left hji] using hits.symm
    · intro x hx y hy h
      have lx := hqmin.trans (inner x (Finset.mem_filter.mp (show x∈G i j from hx)).1).1
      have ly := hqmin.trans (inner y (Finset.mem_filter.mp (show y∈G i j from hy)).1).1
      change x-q*(min i j)=y-q*(min i j) at h
      omega
  have local_square : (∑ i ∈ I, ∑ j ∈ I, (G i j).card) ≤
      ∑ a ∈ A, (C a).card^2 := by
    let hit (i j a : ℕ) := if a+q*i∈S ∧ a+q*j∈S then 1 else 0
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, (A.filter (fun a => a+q*i∈S ∧ a+q*j∈S)).card :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => map_count hi hj))
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ A, hit i j a := by
        simp only [hit,Finset.card_eq_sum_ones,Finset.sum_filter]
      _ = ∑ i ∈ I, ∑ a ∈ A, ∑ j ∈ I, hit i j a :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a ∈ A, ∑ i ∈ I, ∑ j ∈ I, hit i j a := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun a _ => (square_as_pairs I (fun i => a+q*i∈S)).symm)
  have local_mass : (∑ a ∈ A, (C a).card) ≤ L*S.card := by
    calc
      _ = ∑ a ∈ A, ∑ i ∈ I, if a+q*i∈S then 1 else 0 := by
        simp only [C,Finset.card_eq_sum_ones,Finset.sum_filter]
      _ = ∑ i ∈ I, ∑ a ∈ A, if a+q*i∈S then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ I, (A.filter (fun a => a+q*i∈S)).card := by
        simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      _ ≤ ∑ _i ∈ I, S.card := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.card_le_card_of_injOn (fun a => a+q*i)
        · intro a ha
          exact (Finset.mem_filter.mp ha).2
        · exact fun a _ b _ h => Nat.add_right_cancel h
      _ = _ := by simp [hIc]
  have heavy : ∃ a∈A, D*L < (C a).card := by
    by_contra! light
    have moment : (∑ a ∈ A, ((C a).card:ℝ)^2) ≤ D*L*(∑ a ∈ A, ((C a).card:ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun a ha => ?_)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (light a ha) (by positivity)
    have mass : (∑ a ∈ A, ((C a).card:ℝ)) ≤ (L:ℝ)*S.card := by exact_mod_cast local_mass
    have loc : (∑ i ∈ I, ∑ j ∈ I, ((G i j).card:ℝ)) ≤ ∑ a ∈ A, ((C a).card:ℝ)^2 := by
      exact_mod_cast local_square
    have bound := loc.trans (moment.trans (mul_le_mul_of_nonneg_left mass (by positivity)))
    change _ < ((∑ i ∈ I, ∑ j ∈ I, (G i j).card : ℕ):ℝ) at rich
    push_cast at rich
    dsimp [D] at bound
    ring_nf at bound rich
    exact (not_lt_of_ge bound) rich
  obtain ⟨a,ha,hbig⟩ := heavy
  have hpos := Finset.mem_range.mp ha
  refine ⟨a,by omega,?_,hbig⟩
  intro j hj
  have hji := Finset.mem_Icc.mp hj
  have up := Nat.mul_le_mul_left q hji.2
  have dn : q ≤ q*j := by simpa using Nat.mul_le_mul_left q hji.1
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

private theorem reverse_Icc_sum (g : ℕ → ℕ) (L : ℕ) :
    (∑ i ∈ Icc 1 L, g (L+1-i)) = ∑ d ∈ Icc 1 L, g d := by
  refine Finset.sum_bij (fun i _ => L+1-i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have h := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj eq
    have h1 := mem_Icc.mp hi
    have h2 := mem_Icc.mp hj
    omega
  · intro j hj
    have h := mem_Icc.mp hj
    exact ⟨L+1-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem triangular_sum (g : ℕ → ℕ) (L : ℕ) :
    (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, g (max i j - min i j)) =
      L*g 0+2*(∑ d ∈ Icc 1 L, (L-d)*g d) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have insert_row : Icc 1 (L+1) = insert (L+1) (Icc 1 L) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have last : L+1∉Icc 1 L := by simp
    have rev : (∑ j ∈ Icc 1 L, g (max (L+1) j - min (L+1) j)) = ∑ j ∈ Icc 1 L,g j := by
      refine (Finset.sum_congr rfl (fun j hj => ?_)).trans (reverse_Icc_sum g L)
      have h : j ≤ L+1 := by have := (mem_Icc.mp hj).2; omega
      rw [max_eq_left h,min_eq_right h]
    have rev' : (∑ j ∈ Icc 1 L, g (max j (L+1) - min j (L+1))) = ∑ j ∈ Icc 1 L,g j := by
      simpa only [max_comm (L+1),min_comm (L+1)] using rev
    have inc :
        (∑ d ∈ Icc 1 L,(L+1-d)*g d) =
        (∑ d ∈ Icc 1 L,(L-d)*g d)+(∑ d ∈ Icc 1 L,g d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have h := (mem_Icc.mp hd).2
      rw [show L+1-d=L-d+1 by omega,add_mul,one_mul]
    rw [insert_row]
    simp only [Finset.sum_insert last,max_self,min_self,Nat.sub_self,zero_mul,zero_add]
    rw [Finset.sum_add_distrib,rev,rev',ih,inc]
    ring

/-- High triangularly weighted short-shift correlations force a denser window of exactly L terms. -/
theorem triangular_shift_increment {N q L : ℕ} {S T : Finset ℕ} {c : ℝ}
    (hq : 0<q) (hl : 0<L) (hfit : q*L≤N) (hc : 0≤c) (hsub : T⊆S)
    (inner : ∀ x∈T, q*L≤x ∧ x+q*L≤N)
    (rich : (1+c)*(S.card:ℝ)^2*(L:ℝ)^2/N <
      ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L,
        (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ)) :
    ∃ a ≤ N-q*L, (∀ j ∈ Finset.Icc 1 L, a+q*j ∈ Finset.Icc 1 N) ∧
      (1+c)*((S.card:ℝ)/N)*L <
        (((Finset.Icc 1 L).filter (fun j => a+q*j∈S)).card:ℝ) := by
  apply window_shift_increment hq hl hfit hc hsub inner
  rw [triangular_sum (fun h => (T.filter (fun x => x+q*h∈T)).card) L]
  simpa using rich

/-- In particular the gain meets the original N/F length bound on any eligible window length. -/
theorem physical_increment {N q L : ℕ} {S T : Finset ℕ} {F c : ℝ}
    (hq : 0<q) (hl : 0<L) (hfit : q*L≤N) (scale : (N:ℝ)/F ≤ L)
    (hc : 0≤c) (hsub : T⊆S) (inner : ∀ x∈T, q*L≤x ∧ x+q*L≤N)
    (rich : (1+c)*(S.card:ℝ)^2*(L:ℝ)^2/N <
      ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L,
        (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ)) :
    ∃ a d M : ℕ, 0<d ∧ 1≤M ∧
      (∀ j ∈ Finset.Icc 1 M, a+d*j∈Finset.Icc 1 N) ∧ (N:ℝ)/F≤M ∧
      (1+c)*((S.card:ℝ)/N)*M ≤
        (((Finset.Icc 1 M).filter (fun j => a+d*j∈S)).card:ℝ) := by
  obtain ⟨a,_,inside,gain⟩ := triangular_shift_increment hq hl hfit hc hsub inner rich
  exact ⟨a,q,L,hq,hl,inside,scale,gain.le⟩

theorem clip_window {N q L : ℕ} (hq : 0 < q) (hl : 0 < L)
    (fit : L ≤ (N-(q-1))/q) {T S : Finset ℕ}
    (sub : T ⊆ S) (bounds : ∀ x∈T, q≤x ∧ x≤N) (a : ℕ) :
    ∃ b, b+q*L≤N ∧
      ((Finset.Icc 1 L).filter (fun j => a+q*j ∈ T.image (fun x => x+q*L))).card ≤
        ((Finset.Icc 1 L).filter (fun j => b+q*j∈S)).card := by
  classical
  let r := a%q
  let M := (N-r)/q
  let b0 := min (a/q-L) (M-L)
  let k := fun j => a/q+j-L
  let U := (Finset.Icc 1 L).filter (fun j => a+q*j ∈ T.image (fun x => x+q*L))
  have hr : r < q := Nat.mod_lt _ hq
  have hqN : q≤N := by
    have h1 : 1≤(N-(q-1))/q := hl.trans_le fit
    have := (Nat.le_div_iff_mul_le hq).mp h1
    simp at this
    omega
  have hLM : L≤M := fit.trans (Nat.div_le_div_right (Nat.sub_le_sub_left (by omega) N))
  have mtop : q*M≤N-r := Nat.mul_div_le (N-r) q
  have btop : b0+L≤M := by dsimp [b0]; omega
  have outside : r+q*b0+q*L≤N := by
    have m := (Nat.mul_le_mul_left q btop).trans mtop
    rw [Nat.mul_add] at m
    omega
  have decode {j : ℕ} (hj : j∈U) :
      b0 < k j ∧ k j ≤ b0+L ∧ 1 ≤ k j ∧ r+q*k j ∈ S := by
    have h := Finset.mem_filter.mp (show j∈U from hj)
    obtain ⟨x,hx,rep⟩ := Finset.mem_image.mp h.2
    obtain ⟨hqx,hxN⟩ := bounds x hx
    have posj := Finset.mem_Icc.mp h.1
    have xmod : x%q = r := by
      have z := congrArg (fun v : ℕ => v%q) rep
      simpa [r] using z
    have xdiv : x/q+L=a/q+j := by
      have z := congrArg (fun v : ℕ => v/q) rep
      simpa [Nat.add_mul_div_left,hq] using z
    have kx : k j=x/q := by dsimp [k]; rw [←xdiv]; simp
    have xrep : r+q*(k j)=x := by rw [kx,← xmod]; exact Nat.mod_add_div x q
    have kpos : 1≤k j := by rw [kx]; exact (Nat.le_div_iff_mul_le hq).mpr (by simpa using hqx)
    have kmax : k j≤M := (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; omega)
    refine ⟨?_,?_,kpos,xrep.symm ▸ sub hx⟩
    · dsimp [b0]
      omega
    · dsimp [b0]
      omega
  refine ⟨r+q*b0,outside,?_⟩
  apply Finset.card_le_card_of_injOn (fun j => k j-b0)
  · intro j hj
    obtain ⟨h1,h2,_,hin⟩ := decode (show j∈U from hj)
    have add : b0+(k j-b0)=k j := Nat.add_sub_of_le h1.le
    have eq : r+q*b0+q*(k j-b0)=r+q*k j := by rw [Nat.add_assoc,←Nat.mul_add,add]
    change k j-b0∈(Finset.Icc 1 L).filter (fun v => r+q*b0+q*v∈S)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm ▸ hin⟩
  · intro i hi j hj eq
    have xi := decode (show i∈U from hi)
    have xj := decode (show j∈U from hj)
    change k i-b0=k j-b0 at eq
    dsimp [k] at eq xi xj
    omega

/-- An arbitrary subfamily of points may be used. Only values below the step lie outside all positive-indexed windows. -/
theorem supported_local_increment {N q L : ℕ} {S T : Finset ℕ} {c : ℝ}
    (hq : 0<q) (hl : 0<L) (fit : L≤(N-(q-1))/q)
    (hc : 0≤c) (sub : T⊆S) (bounds : ∀x∈T,q≤x ∧ x≤N)
    (rich : (1+c)*((S.card:ℝ)/N)*(T.card:ℝ)*(L:ℝ)^2 <
      ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L,
        (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ)) :
    ∃ b, b+q*L≤N ∧
      (1+c)*((S.card:ℝ)/N)*L <
        (((Finset.Icc 1 L).filter (fun j => b+q*j∈S)).card:ℝ) := by
  classical
  by_cases hempty : T=∅
  · subst T
    simp at rich
  let z := q*L
  let N' := N+2*z
  let U := T.image (fun x => x+z)
  let D := (1+c)*((S.card:ℝ)/N)
  let c' := D*(N':ℝ)/(T.card:ℝ)-1
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have ht : (0:ℝ)<T.card := by exact_mod_cast (Finset.card_pos.mpr ⟨u,hu⟩)
  have hn : (0:ℝ)<N := by
    exact_mod_cast hq.trans_le ((bounds u hu).1.trans (bounds u hu).2)
  have hN' : N≤N' := by dsimp [N']; omega
  have hN'r : (N:ℝ)≤N' := by exact_mod_cast hN'
  have hN'p := hn.trans_le hN'r
  have hD : 0≤D := by dsimp [D]; positivity
  have inj : Function.Injective (fun x : ℕ => x+z) := fun _ _ eq => Nat.add_right_cancel eq
  have hU : U.card=T.card := Finset.card_image_of_injective T inj
  have shifted (x : ℕ) : x+z∈U ↔ x∈T := by
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hx
      exact (Nat.add_right_cancel eq) ▸ hy
    · exact Finset.mem_image_of_mem _
  have autoc (h : ℕ) :
      (U.filter (fun x => x+q*h∈U)).card=(T.filter (fun x => x+q*h∈T)).card := by
    change ((T.image (fun x => x+z)).filter (fun x => x+q*h∈U)).card=_
    rw [Finset.filter_image,Finset.card_image_of_injective _ inj]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro x _
    rw [show x+z+q*h=(x+q*h)+z by omega]
    exact shifted _
  have hc' : 0≤c' := by
    have dmass : D*(N:ℝ)=(1+c)*S.card := by dsimp [D]; field_simp
    have ts : (T.card:ℝ)≤S.card := by exact_mod_cast Finset.card_le_card sub
    have budget : (T.card:ℝ)≤D*N' := calc
      (T.card:ℝ) ≤ S.card := ts
      _ ≤ (1+c)*S.card := by nlinarith [mul_nonneg hc (show (0:ℝ)≤S.card by positivity)]
      _ = D*N := dmass.symm
      _ ≤ D*N' := mul_le_mul_of_nonneg_left hN'r hD
    dsimp [c']
    have h := (le_div_iff₀ ht).mpr (show (1:ℝ)*T.card≤D*N' by simpa using budget)
    linarith
  have coef : (1+c')*(U.card:ℝ)/(N':ℝ)=D := by
    rw [hU]
    dsimp [c']
    field_simp
    ring
  have interior : ∀ x∈U, q*L≤x ∧ x+q*L≤N' := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have := (bounds v hv).2
    dsimp [z,N']
    omega
  have domain : q*L≤N' := by dsimp [N',z]; omega
  have high : (1+c')*(U.card:ℝ)^2*(L:ℝ)^2/(N':ℝ) <
      ((L*U.card+2*(∑ h ∈ Finset.Icc 1 L,
        (L-h)*(U.filter (fun x => x+q*h∈U)).card):ℕ):ℝ) := by
    rw [show (1+c')*(U.card:ℝ)^2*(L:ℝ)^2/(N':ℝ) =
      ((1+c')*(U.card:ℝ)/(N':ℝ))*(U.card:ℝ)*(L:ℝ)^2 by ring,coef]
    simpa only [hU,autoc] using rich
  obtain ⟨a,_,_,gain⟩ := triangular_shift_increment hq hl domain hc'
    (Finset.Subset.refl U) interior high
  have geq : (1+c')*((U.card:ℝ)/(N':ℝ))=D := by
    rw [←mul_div_assoc,coef]
  rw [geq] at gain
  obtain ⟨b,hb,retain⟩ := clip_window hq hl fit sub bounds a
  exact ⟨b,hb,gain.trans_le (by exact_mod_cast retain)⟩

end OMA.Erdos142LocalWindows

-- Credit: @RGerhardt-Pressmind

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1_H2_R1.H1 := OMA.Erdos142LocalWindows.supported_local_increment
