import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

/-! A prime dividing an ordinary successor below 30,000 is read from
a finite table after the three known primes have been cancelled. -/
namespace OMA.FortySevenSmallSupplier
open Finset

private def pool (row : Fin 3) : ℕ :=
  if row=0 then 8608629087 else if row=1 then 2152976517 else 8631514233

private def charge (row : Fin 3) : ℕ := if row=1 then 27 else 9

private def options (row : Fin 3) : Finset ℕ :=
  if row=0 then {761,1523,9397,15493}
  else if row=1 then {761,1523,15493,18287,18541}
  else {761,1523,7873,18541}

private def witnesses0 : Array ℕ := #[0,2,11,2,3,2,0,2,5,0,3,2,0,2,7,2,3,2,0,2,5,2,3,2,11,2,13,0,3,2,13,2,17,2,3,2,0,2,5,2,3,2,7,2,37,0,3,2,5,2,7,2,3,2,0,2,13,2,3,2,19,2,31,0,3,2,17,2,5,2,3,2,0,2,0,2,3,2,5,2,5,0,3,2,7,2,67,2,3,2,0,2,7,2,3,2,73,2,5,0,3,2,17,2,47,2,3,2,0,2,61,2,3,2,31,2,29,0,3,2,7,2,0,2,3,2,0,2,5,2,3,2,11,2,7,0,3,2,5,2,23,2,3,2,0,2,73,2,3,2,43,2,97,0,3,2,11,2,5,2,3,2,0,2,59,2,3,2,5,2,5,0,3,2,19,2,7,2,3,2,0,2,29,2,3,2,13,2,5,0,3,2,37,2,71,2,3,2,0,2,11,2,3,2,7,2,103,0,3,2,5,2,13,2,3,2,0,2,5,2,3,2,11,2,7,0,3,2,5,2,5,2,3,2,0,2,17,0,0,0]

private def witnesses1 : Array ℕ := #[0,2,11,2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,5,2,3,2,11,2,13,0,3,2,13,2,17,2,3,2,7,2,5,2,3,2,7,2,37,2,3,2,5,2,7,2,3,2,0,2,13,2,3,2,19,2,31,2,3,2,17,2,5,2,3,2,41,2,37,2,3,2,5,2,5,0,3,2,7,2,67,2,3,2,11,2,7,2,3,2,73,2,5,2,3,2,17,2,47,2,3,2,0,2,61,2,3,2,31,2,29,2,3,2,7,2,0,2,3,2,7,2,5,2,3,2,11,2,7,0,3,2,5,2,23,2,3,2,0,2,0,2,3,2,43,2,97,2,3,2,11,2,5,2,3,2,0,2,59,2,3,2,5,2,5,2,3,2,19,2,7,2,3,2,5,2,29,2,3,2,13,2,5,0,3,2,37,2,71,2,3,2,5,2,11,2,3,2,7,2,103,2,3,2,5,2,13,2,3,2,0,2,5,2,3,2,11,2,7,2,3,2,5,2,5,2,3,2,13,2,17,0,0,0]

private def witnesses2 : Array ℕ := #[0,2,11,2,3,2,0,2,5,0,3,2,0,2,7,2,3,2,0,2,5,2,3,2,11,2,13,0,3,2,13,2,17,2,3,2,0,2,5,2,3,2,7,2,37,0,3,2,5,2,7,2,3,2,0,2,13,2,3,2,19,2,0,0,3,2,17,2,5,2,3,2,0,2,37,2,3,2,5,2,5,0,3,2,7,2,67,2,3,2,0,2,7,2,3,2,73,2,5,0,3,2,17,2,47,2,3,2,0,2,61,2,3,2,31,2,29,0,3,2,7,2,61,2,3,2,0,2,5,2,3,2,11,2,7,0,3,2,5,2,23,2,3,2,0,2,0,2,3,2,43,2,97,0,3,2,11,2,5,2,3,2,0,2,59,2,3,2,5,2,5,0,3,2,19,2,7,2,3,2,0,2,29,2,3,2,13,2,5,0,3,2,37,2,71,2,3,2,0,2,11,2,3,2,7,2,103,0,3,2,5,2,13,2,3,2,0,2,5,2,3,2,11,2,7,0,3,2,5,2,5,2,3,2,0,2,17,0,0,0]

private def chosen (r : Fin 3) (k : ℕ) : ℕ :=
  if r=0 then witnesses0[k]?.getD 0 else if r=1 then witnesses1[k]?.getD 0
  else witnesses2[k]?.getD 0

private def good (row : Fin 3) (k : ℕ) : Prop :=
  let q := 127*k-1
  let w := chosen row k
  236<k ∨ q∈options row ∨ q≤1 ∨ (1<w ∧ w<q ∧ w∣q) ∨ charge row∣q+1 ∨
    (w.Prime ∧ w≠2 ∧ w≤127 ∧ ¬w∣257*pool row ∧ w∣q+1)

private instance (row : Fin 3) (k : ℕ) : Decidable (good row k) := by
  unfold good
  infer_instance

private theorem block0 (r : Fin 3) : ∀t : Fin 16, good r (0+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block1 (r : Fin 3) : ∀t : Fin 16, good r (16+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block2 (r : Fin 3) : ∀t : Fin 16, good r (32+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block3 (r : Fin 3) : ∀t : Fin 16, good r (48+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block4 (r : Fin 3) : ∀t : Fin 16, good r (64+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block5 (r : Fin 3) : ∀t : Fin 16, good r (80+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block6 (r : Fin 3) : ∀t : Fin 16, good r (96+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block7 (r : Fin 3) : ∀t : Fin 16, good r (112+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block8 (r : Fin 3) : ∀t : Fin 16, good r (128+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block9 (r : Fin 3) : ∀t : Fin 16, good r (144+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block10 (r : Fin 3) : ∀t : Fin 16, good r (160+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block11 (r : Fin 3) : ∀t : Fin 16, good r (176+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block12 (r : Fin 3) : ∀t : Fin 16, good r (192+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block13 (r : Fin 3) : ∀t : Fin 16, good r (208+t.val) := by
  fin_cases r <;> decide +kernel

private theorem block14 (r : Fin 3) : ∀t : Fin 16, good r (224+t.val) := by
  fin_cases r <;> decide +kernel

private theorem tables (row : Fin 3) (k : Fin 237) : good row k.val := by
  let j : Fin 15 := ⟨k.val/16, by have := k.isLt; omega⟩
  let t : Fin 16 := ⟨k.val%16,Nat.mod_lt _ (by decide)⟩
  have all (i : Fin 15) : ∀t : Fin 16, good row (16*i.val+t.val) := by
    fin_cases i
    · exact block0 row
    · exact block1 row
    · exact block2 row
    · exact block3 row
    · exact block4 row
    · exact block5 row
    · exact block6 row
    · exact block7 row
    · exact block8 row
    · exact block9 row
    · exact block10 row
    · exact block11 row
    · exact block12 row
    · exact block13 row
    · exact block14 row
  have v := all j t
  have eq : 16*j.val+t.val=k.val := by dsimp [j,t]; omega
  simpa only [eq] using v

private theorem binary (a : ℕ) : ¬127∣2^a+1 := by
  intro hd
  have plus : 127 ∣ (2^a)^7+1 := hd.trans (by
    simpa only [one_pow] using (show Odd 7 by decide).nat_add_dvd_pow_add_pow (2^a) 1)
  have cyc : 2^7 ≡ 1 [MOD 127] := by decide
  have eq : (2^a)^7=(2^7)^a := by rw [←pow_mul,←pow_mul,mul_comm a 7]
  have mod2 : (2^a)^7+1 ≡ 2 [MOD 127] := by
    rw [eq]
    simpa using (cyc.pow a).add_right 1
  exact (by decide : ¬127∣2) ((mod2.dvd_iff (dvd_refl 127)).mp plus)

private theorem not_product {S : Finset ℕ} (pr : ∀ r∈S,127<r ∧ r.Prime)
    {w : ℕ} (pp : w.Prime) (hs : w≤127) : ¬w∣∏p∈S,p := by
  intro m
  obtain ⟨r,hr,div⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp m
  have e := (Nat.prime_dvd_prime_iff_eq pp (pr r hr).2).mp div
  have := (pr r hr).1
  omega

private theorem not_twos {p : ℕ} (pp : p.Prime) (off : p≠2) (k : ℕ) : ¬p∣2^k := by
  intro h
  exact off ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))

private theorem resolved {a t : ℕ} {S : Finset ℕ} (row : Fin 3)
    (pr : ∀ r∈S,127<r ∧ r.Prime)
    (eq : (2^a+1)*2^t*(∏r∈S,(r+1)) =
      2^(a+1)*(257*pool row)*(∏r∈S,r))
    (cost : ∀r∈S,¬charge row∣r+1) :
    ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧ (30000≤q ∨ q∈options row) := by
  have pp : Nat.Prime 127 := by decide
  let u := (257*pool row)/127
  have money : ∀ k : Fin 3, 257*pool k=127*((257*pool k)/127) ∧
      ¬127∣(257*pool k)/127 := by decide +kernel
  have he : 257*pool row=127*u := (money row).1
  have hrest : ¬127∣u := (money row).2
  let right := 2^(a+1)*u*(∏r∈S,r)
  have rhs : 2^(a+1)*(257*pool row)*(∏r∈S,r)=127*right := by rw [he]; dsimp [right]; ring
  have nou : ¬127∣right := by
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · rcases pp.dvd_mul.mp h with h|h
      · exact not_twos pp (by decide) _ h
      · exact hrest h
    · exact not_product pr pp (by decide) h
  have lhs : 127∣(2^a+1)*2^t*(∏r∈S,(r+1)) := by
    rw [eq,rhs]; exact dvd_mul_right _ _
  have inc : 127∣∏r∈S,(r+1) := by
    rcases pp.dvd_mul.mp lhs with h|h
    · rcases pp.dvd_mul.mp h with h|h
      · exact (binary a h).elim
      · exact (not_twos pp (by decide) t h).elim
    · exact h
  obtain ⟨q,hq,dq⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x+1)).mp inc
  refine ⟨q,hq,dq,?_,?_⟩
  · intro r hr dr
    by_contra hne
    have sub : ({r,q}:Finset ℕ)⊆S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hq)
    have ab := prod_dvd_prod_of_subset ({r,q}:Finset ℕ) S (fun x : ℕ => x+1) sub
    have dv : 127*127∣∏x∈S,(x+1) := (Nat.mul_dvd_mul dr dq).trans (by simpa [hne] using ab)
    have large := dv.trans (dvd_mul_left (∏x∈S,(x+1)) ((2^a+1)*2^t))
    rw [eq,rhs] at large
    exact nou ((Nat.mul_dvd_mul_iff_left (by decide : 0<127)).mp large)
  · by_cases big : 30000≤q
    · exact Or.inl big
    right
    obtain ⟨k,hk⟩ := dq
    have hqk : q=127*k-1 := by omega
    have small : k<237 := by omega
    have hit := tables row ⟨k,small⟩
    let w := chosen row k
    change 236<k ∨ 127*k-1∈options row ∨ 127*k-1≤1 ∨
      (1<w ∧ w<127*k-1 ∧ w∣127*k-1) ∨ charge row∣127*k-1+1 ∨
      (w.Prime ∧ w≠2 ∧ w≤127 ∧ ¬w∣257*pool row ∧ w∣127*k-1+1) at hit
    rw [←hqk] at hit
    rcases hit with far|ok|low|⟨w1,wq,div⟩|used|⟨wp,w2,ws,wg,div⟩
    · omega
    · exact ok
    · have := (pr q hq).1;omega
    · rcases (Nat.dvd_prime (pr q hq).2).mp div with eq|eq <;> omega
    · exact (cost q hq used).elim
    · have pdiv := div.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hq)
      have full := pdiv.trans (dvd_mul_left (∏x∈S,(x+1)) ((2^a+1)*2^t))
      rw [eq] at full
      rcases wp.dvd_mul.mp full with first|last
      · rcases wp.dvd_mul.mp first with two|poolD
        · exact (not_twos wp w2 _ two).elim
        · exact (wg poolD).elim
      · exact (not_product pr wp ws last).elim

private theorem cancel {R T : Finset ℕ} (sub : T⊆R) {x y l d l' d' c : ℕ}
    (hc : 0<c) (hl : l*(∏ p∈T,(p+1))=c*l') (hd : d*(∏p∈T,p)=c*d')
    (bal : x*l*(∏p∈R,(p+1))=y*d*(∏p∈R,p)) :
    x*l'*(∏p∈R\T,(p+1))=y*d'*(∏p∈R\T,p) := by
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at bal
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = x*(c*l')*(∏ p ∈ R \ T,(p+1)) := by ring
    _ = x*l*((∏ p ∈ R \ T,(p+1))*(∏ p ∈ T,(p+1))) := by rw [← hl]; ring
    _ = y*d*((∏ p ∈ R \ T,p)*(∏ p ∈ T,p)) := bal
    _ = y*(c*d')*(∏ p ∈ R \ T,p) := by rw [← hd]; ring
    _ = _ := by ring

private theorem ordinary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro a i j R pr bal charges hit hsmall
  let T := ({i,j,127}:Finset ℕ)
  let S := R\T
  have sub : T⊆R := by dsimp only [T]; rw [←hsmall]; exact filter_subset _ _
  have both (r : ℕ) (hr : r∈S) : r∈R ∧ 127<r := by
    have m := mem_sdiff.mp hr
    refine ⟨m.1,?_⟩
    by_contra! low
    exact m.2 (by change r∈({i,j,127}:Finset ℕ); rw [←hsmall]; exact mem_filter.mpr ⟨m.1,low⟩)
  have into (r : ℕ) (hr : r∈R) (high : 127<r) : r∈S := by
    apply mem_sdiff.mpr
    refine ⟨hr,?_⟩
    change r∉({i,j,127}:Finset ℕ)
    rw [←hsmall]
    exact fun m => (Nat.not_le_of_gt high) (mem_filter.mp m).2
  have nine (mem : 71∈T) (r : ℕ) (hr : r∈S) : ¬9∣r+1 := by
    intro d
    have m71 : 71∈R.filter (fun r => 9∣r+1) := mem_filter.mpr ⟨sub mem,by decide⟩
    have mr : r∈R.filter (fun r => 9∣r+1) := mem_filter.mpr ⟨(both r hr).1,d⟩
    have ne : r≠71 := by have := (both r hr).2;omega
    have hs : ({r,71}:Finset ℕ)⊆R.filter (fun r => 9∣r+1) := Finset.insert_subset mr (Finset.singleton_subset_iff.mpr m71)
    have sz := card_le_card hs
    simp [ne] at sz
    have cap := charges.2
    omega
  have base : (2^a+1)*(2^27*48)*(∏p∈R,(p+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏p∈R,p) := by
    simpa only [show 47+1=48 by decide,Nat.mul_assoc] using bal
  have applyRow (k : Fin 3) (t c : ℕ) (hc : 0<c)
      (num : (2^27*48)*(∏p∈T,(p+1))=c*2^t)
      (den : (3^5*257*37*31*47)*(∏p∈T,p)=c*(257*pool k))
      (clean : ∀r∈S,¬charge k∣r+1) :
      ∃q∈R,127<q ∧ 127∣q+1 ∧ (∀r∈R,127<r → 127∣r+1 → r=q) ∧
        (30000≤q ∨ q∈options k) := by
    have eq := cancel sub hc num den base
    obtain ⟨q,hm,d,u,options⟩ := resolved k (fun r hr => ⟨(both r hr).2,(pr r (both r hr).1).2⟩) eq clean
    exact ⟨q,(both q hm).1,(both q hm).2,d,fun r hr h e => u r (into r hr h) e,options⟩
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact applyRow 0 42 837 (by decide) (by decide +kernel) (by decide +kernel) (nine (by decide))
  · exact applyRow 1 40 3441 (by decide) (by decide +kernel) (by decide +kernel)
      (fun r hr => charges.1 r (both r hr).1)
  · exact applyRow 2 42 999 (by decide) (by decide +kernel) (by decide +kernel) (nine (by decide))

end OMA.FortySevenSmallSupplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H4 := OMA.FortySevenSmallSupplier.ordinary
