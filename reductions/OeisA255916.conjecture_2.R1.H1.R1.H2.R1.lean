import OMAReductions.R_OeisA255916_conjecture_2_R1_H1_R1

/-! For two squares, She and Wu, Lemma 2.2(i) (arXiv:2010.02067), gives the
first ternary representation on taking N = 4n + 1 and λ = 1. For the
hexagonal case the second representation follows from Dickson's exception
list as recorded by Z.-W. Sun, equation (4.13) (arXiv:0905.0635).
The scaled norm identity below makes the ordinary hexagonal index nonnegative.
For instance it removes n = 1 mod 9 and n = 126 mod 361 from the third step.
Credit: @zipzagster -/

namespace OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1

/-- The specialization of She and Wu's ternary-form representation needed for k=4. -/
def H1 : Prop := ∀ n : ℕ, ∃ a b c : ℤ,
    40*(n:ℤ)+9 = a^2+10*b^2+10*c^2

/-- The residue classes of Dickson's form used by the sign correction for k=6. -/
def H2 : Prop := ∀ N : ℕ, N%8=6 → (N%5=1 ∨ N%5=4) →
    ∃ w u v : ℤ, (N:ℤ)=w^2+5*u^2+40*v^2

/-- The remaining polygonal orders and, for k=6, the indices outside the
    square-divisor families handled by the norm identity. -/
def H3 : Prop := ∀ k : ℕ, (4,k) ∈ OeisA255916.sunPolygonalPairsSet1 → k ≠ 4 →
    ∀ n : ℕ, (k=6 → ∀ t : ℕ, 0<t → ¬ (2*t^2+1)^2 ∣ 40*n+14) →
    OeisA255916.IsSumOfGmPjPk 7 n 4 k

namespace Arithmetic
theorem polygonal_four_eq (x : ℕ) : Nat.polygonalNumber 4 x=x^2 := by
  cases x with
  | zero => decide
  | succ j =>
    unfold Nat.polygonalNumber
    simp only [show 4-2=2 by decide,Nat.add_one_sub_one, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]
    ring

theorem two_mul_polygonal (k y : ℕ) :
    2*(Nat.polygonalNumber k y) = (k-2)*y*(y-1)+2*y := by
  unfold Nat.polygonalNumber
  rw [Nat.mul_add]
  congr 1
  apply Nat.mul_div_cancel'
  cases y with
  | zero => simp
  | succ b =>
    rw [Nat.add_one_sub_one,Nat.mul_assoc,Nat.mul_comm (b+1) b]
    exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one b) _

theorem cast_two_mul_polygonal (k y : ℕ) :
    2*(Nat.polygonalNumber k y:ℤ) = ((k-2:ℕ):ℤ)*y*((y:ℤ)-1)+2*y := by
  have h := congrArg (fun z : ℕ => (z:ℤ)) (two_mul_polygonal k y)
  cases y with
  | zero => simp
  | succ b => push_cast at h ⊢; simpa using h


private theorem parity8 : ∀ a b c : ZMod 8,
    a^2 + 10*b^2 + 10*c^2 = 1 → b.val%2=0 ∧ c.val%2=0 := by decide +kernel

private theorem ends10 : ∀ a : ZMod 10, a^2=9 → a.val=3 ∨ a.val=7 := by decide +kernel

theorem polygonal_of_ternary (n : ℕ) (a b c : ℤ)
    (h : 40*(n:ℤ)+9=a^2+10*b^2+10*c^2) :
    OeisA255916.IsSumOfGmPjPk 7 n 4 4 := by
  have h8 := congrArg (Int.castRingHom (ZMod 8)) h
  have h10 := congrArg (Int.castRingHom (ZMod 10)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast] at h8 h10
  have mod8 := parity8 (a:ZMod 8) (b:ZMod 8) (c:ZMod 8) (by
    rw [← h8]
    rw [show (40 : ZMod 8)=0 by decide,zero_mul,zero_add]
    decide)
  have mod10 := ends10 (a:ZMod 10) (by
    simpa only [show (40:ZMod 10)=0 by decide,show (10:ZMod 10)=0 by decide,
      zero_mul,zero_add,add_zero] using h10.symm)
  have hb := ZMod.val_intCast (n:=8) b
  have hc := ZMod.val_intCast (n:=8) c
  have ha := ZMod.val_intCast (n:=10) a
  change (((b:ZMod 8).val:ℕ):ℤ) = b % 8 at hb
  change (((c:ZMod 8).val:ℕ):ℤ) = c % 8 at hc
  change (((a:ZMod 10).val:ℕ):ℤ) = a % 10 at ha
  have eb : b = 2*(b/2) := by omega
  have ec : c = 2*(c/2) := by omega
  obtain ⟨u,hu⟩ : ∃ u : ℤ, (10*u-3)^2=a^2 := by
    rcases mod10 with pos | neg
    · refine ⟨(-a+3)/10,?_⟩
      rw [show 10*((-a+3)/10)-3 = -a by omega,neg_sq]
    · refine ⟨(a+3)/10,?_⟩
      rw [show 10*((a+3)/10)-3 = a by omega]
  refine ⟨u,(b/2).natAbs,(c/2).natAbs,?_⟩
  rw [polygonal_four_eq,polygonal_four_eq]
  change ((5*u^2-3*u)/2).toNat + _ + _ = n
  have nonneg : 0 ≤ 5*u^2-3*u := by
    by_cases hz : u≤0
    · nlinarith only [hz,sq_nonneg u]
    · nlinarith only [mul_nonneg (by omega : 0≤u) (by omega : 0≤u-1)]
  have eq : 5*u^2-3*u+2*(b/2)^2+2*(c/2)^2=2*(n:ℤ) := by
    have bb := congrArg (fun x : ℤ => x^2) eb
    have cc := congrArg (fun x : ℤ => x^2) ec
    nlinarith only [bb,cc,hu,h]
  zify
  simp only [Int.toNat_of_nonneg (by omega : 0≤(5*u^2-3*u)/2),sq_abs]
  omega


private theorem residue40 : ∀ w u : ZMod 40, w^2+5*u^2=14 →
    (w.val%10=3 ∨ w.val%10=7) ∧ u.val%2=1 := by decide +kernel

private theorem shape_from_scaled (n : ℕ) (w U V : ℤ)
    (h : 40*(n:ℤ)+14=w^2+5*U^2+40*V^2) :
    (w%10=3 ∨ w%10=7) ∧ U%2=1 := by
  have e := congrArg (Int.castRingHom (ZMod 40)) h
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom,Int.cast_natCast,
    show (40:ZMod 40)=0 by decide,zero_mul,zero_add,add_zero] at e
  obtain ⟨wshape,uodd⟩ := residue40 (w:ZMod 40) (U:ZMod 40) e.symm
  have cw := ZMod.val_intCast (n:=40) w
  have cu := ZMod.val_intCast (n:=40) U
  change (((w:ZMod 40).val:ℕ):ℤ)=w%40 at cw
  change (((U:ZMod 40).val:ℕ):ℤ)=U%40 at cu
  omega

private theorem from_good_hex_root (n : ℕ) (w y x : ℤ) (hw : w%10=3 ∨ w%10=7)
    (hy : 0≤y) (res : y%4=3)
    (h : 40*(n:ℤ)+14=w^2+5*y^2+40*x^2) : OeisA255916.IsSumOfGmPjPk 7 n 4 6 := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (10*z-3)^2=w^2 := by
    rcases hw with h | h
    · refine ⟨(-w+3)/10,?_⟩
      rw [show 10*((-w+3)/10)-3= -w by omega, neg_sq]
    · exact ⟨(w+3)/10, by rw [show 10*((w+3)/10)-3=w by omega]⟩
  let Y := ((y+1)/4).toNat
  have eY : y=4*(Y:ℤ)-1 := by dsimp [Y]; omega
  have sqY := congrArg (fun q : ℤ => q^2) eY
  have hex := cast_two_mul_polygonal 6 Y
  norm_num at hex
  have positive : 0≤5*z^2-3*z := by
    by_cases hn : z≤0
    · nlinarith only [sq_nonneg z,hn]
    · nlinarith only [mul_nonneg (by omega : 0≤z) (by omega : 0≤z-1)]
  refine ⟨z,x.natAbs,Y,?_⟩
  rw [polygonal_four_eq]
  change ((5*z^2-3*z)/2).toNat + (x.natAbs)^2 + _ = n
  zify
  simp only [Int.toNat_of_nonneg (by omega : 0≤(5*z^2-3*z)/2),sq_abs]
  have h2 : 5*z^2-3*z + 2*x^2 + 2*(Nat.polygonalNumber 6 Y : ℤ) = 2*n := by
    nlinarith only [sqY,hz,h,hex]
  omega

/-- The identical scaling factor has two norm decompositions whose positive
first coordinates are opposite modulo four. -/
theorem positive_hexagonal_of_scaled_form (n r A t : ℕ) (w u v : ℤ)
    (hnorm : r^2 = A^2+8*t^2) (hmod : 4 ∣ A+r)
    (h : 40*(n:ℤ)+14=(r:ℤ)^2*(w^2+5*u^2+40*v^2)) :
    OeisA255916.IsSumOfGmPjPk 7 n 4 6 := by
  let U := |u|
  let V := |v|
  have hU : U^2=u^2 := sq_abs _
  have hV : V^2=v^2 := sq_abs _
  let w' := (r:ℤ)*w
  have one : 40*(n:ℤ)+14=w'^2+5*((r:ℤ)*U)^2+40*((r:ℤ)*V)^2 := by
    dsimp [w']; rw [mul_pow,mul_pow,mul_pow,hU,hV]; linear_combination h
  obtain ⟨hw,ho⟩ := shape_from_scaled _ _ _ _ one
  by_cases good : ((r:ℤ)*U)%4=3
  · exact from_good_hex_root n _ _ _ hw (mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _)) good one
  let y' := (A:ℤ)*U+8*t*V
  let x' := (t:ℤ)*U-A*V
  have N : (r:ℤ)^2 = (A:ℤ)^2+8*(t:ℤ)^2 := by exact_mod_cast hnorm
  have two : 40*(n:ℤ)+14=w'^2+5*y'^2+40*x'^2 := by
    rw [one]
    dsimp [y',x']
    linear_combination (5*U^2+40*V^2)*N
  obtain ⟨l,hl⟩ := hmod
  have e : (A:ℤ)+r=4*l := by exact_mod_cast hl
  have dy : y'+(r:ℤ)*U=4*((l:ℤ)*U + 2*t*V) := by dsimp [y']; linear_combination U*e
  exact from_good_hex_root n _ _ _ hw
    (show 0≤y' by dsimp [y',U,V]; positivity) (by omega) two


private theorem param_residues : ∀ T Q : ZMod 40, (2*T^2+1)^2*Q=14 →
    Q.val%8=6 ∧ (Q.val%5=1 ∨ Q.val%5=4) := by decide +kernel

/-- For r=2t²+1, the square divisor condition alone is sufficient after
invoking the stated ternary-form theorem. -/
theorem hexagonal_family (rep : H2) (n t : ℕ) (ht : 0<t)
    (div : (2*t^2+1)^2 ∣ 40*n+14) :
    OeisA255916.IsSumOfGmPjPk 7 n 4 6 := by
  obtain ⟨Q,hQ⟩ := div
  have residue := congrArg (fun j : ℕ => (j:ZMod 40)) hQ
  push_cast at residue
  rw [show (40:ZMod 40)=0 by decide,zero_mul,zero_add] at residue
  obtain ⟨rr8,rr5⟩ := param_residues t Q residue.symm
  rw [ZMod.val_natCast] at rr8 rr5
  have h8 : Q%8=6 := by omega
  have h5 : Q%5=1 ∨ Q%5=4 := by omega
  obtain ⟨w,u,v,h⟩ := rep Q h8 h5
  let a := 2*t^2-1
  have ha : a+1=2*t^2 := by
    dsimp only [a]
    have hp : 0<t^2 := pow_pos ht _
    omega
  have hr : 2*t^2+1=a+2 := by omega
  apply positive_hexagonal_of_scaled_form n (2*t^2+1) a t w u v
  · rw [hr]
    nlinarith only [ha]
  · refine ⟨t^2,?_⟩
    omega
  · have cast : 40*(n:ℤ)+14=((2*t^2+1:ℕ):ℤ)^2*(Q:ℤ) := by exact_mod_cast hQ
    exact cast.trans (congrArg (fun x : ℤ => ((2*t^2+1:ℕ):ℤ)^2*x) h)


end Arithmetic

theorem main : H1 → H2 → H3 → OMA.R_OeisA255916_conjecture_2_R1_H1_R1.H2 := by
  intro twoSquares ternary rest k hk n
  by_cases square : k = 4
  · subst k
    obtain ⟨a,b,c,h⟩ := twoSquares n
    exact Arithmetic.polygonal_of_ternary n a b c h
  by_cases scaled : k = 6 ∧ ∃ t : ℕ, 0 < t ∧ (2*t^2+1)^2 ∣ 40*n+14
  · obtain ⟨rfl,t,ht,hd⟩ := scaled
    exact Arithmetic.hexagonal_family ternary n t ht hd
  · exact rest k hk square n (fun h t ht hd => scaled ⟨h,t,ht,hd⟩)

end OMA.R_OeisA255916_conjecture_2_R1_H1_R1_H2_R1
