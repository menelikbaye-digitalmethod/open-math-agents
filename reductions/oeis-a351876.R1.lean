import OMAStatements.S_oeis_a351876

namespace OMA.DigitCube
open OMA.S_oeis_a351876

theorem iter_shift (n t : ℕ) : iterNonzeroDigitCube n (t+1) =
    iterNonzeroDigitCube (nonzeroDigitCube n) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg nonzeroDigitCube ih

theorem persist {n t : ℕ} (h : iterNonzeroDigitCube n t=1) (u : ℕ) :
    iterNonzeroDigitCube n (t+u)=1 := by
  induction u with
  | zero => simpa using h
  | succ u ih => change nonzeroDigitCube (iterNonzeroDigitCube n (t+u))=1; rw [ih];decide

theorem collapse (one : ∀ n,iterNonzeroDigitCube n 11=1 → iterNonzeroDigitCube n 10=1)
    (n t : ℕ) (hit : iterNonzeroDigitCube n t=1) : iterNonzeroDigitCube n 10=1 := by
  induction t generalizing n with
  | zero => simpa using persist hit 10
  | succ t ih => rw [iter_shift] at hit;exact one n ((iter_shift n 10).trans (ih _ hit))

private theorem smooth (L : List ℕ) (bound : ∀ d∈L,d<10) :
    ∃ a b c e : ℕ, (L.filter (fun d => d ≠ 0)).prod = 2^a*3^b*5^c*7^e := by
  induction L with
  | nil => exact ⟨0,0,0,0,by decide⟩
  | cons d ds ih =>
    obtain ⟨a,b,c,e,he⟩ := ih (fun k mem => bound k (by simp [mem]))
    have hd := bound d (by simp)
    have step (u v w z : ℕ) (hv : d = 2^u*3^v*5^w*7^z) (pos : d≠0) :
        (List.filter (fun k => decide (k≠0)) (d::ds)).prod =
        2^(a+u)*3^(b+v)*5^(c+w)*7^(e+z) := by
      simp only [List.filter_cons,decide_eq_true pos,if_true,List.prod_cons]
      rw [he,hv];simp only [pow_add];ring
    interval_cases d
    · exact ⟨a,b,c,e,by simpa using he⟩
    · exact ⟨_,_,_,_,step 0 0 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 1 0 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 0 1 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 2 0 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 0 0 1 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 1 1 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 0 0 0 1 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 3 0 0 0 (by decide) (by decide)⟩
    · exact ⟨_,_,_,_,step 0 2 0 0 (by decide) (by decide)⟩

private theorem shape (k : ℕ) : ∃ a b e z : ℕ, ∃ p ∈ ({2,5} : Finset ℕ),
    nonzeroDigitCube k = 10^(3*z)*(p^a*3^b*7^e)^3 := by
  obtain ⟨a,b,c,e,eq⟩ := smooth (Nat.digits 10 k) (fun _ h => Nat.digits_lt_base (by decide) h)
  unfold nonzeroDigitCube;rw [eq]
  by_cases le : c≤a
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    refine ⟨r,b,e,c,2,by decide,?_⟩
    rw [show 3*c=c*3 by omega,pow_mul,←mul_pow]
    apply congrArg (fun x : ℕ => x^3)
    rw [show (10:ℕ)=(2*5) by decide, mul_pow, pow_add];ring
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show a≤c by omega)
    refine ⟨r,b,e,a,5,by decide,?_⟩
    rw [show 3*a=a*3 by omega,pow_mul,←mul_pow]
    apply congrArg (fun x : ℕ => x^3)
    rw [show (10:ℕ)=(2*5) by decide, mul_pow, pow_add];ring

theorem zeros (k z t : ℕ) (hk : 0<k) :
    iterNonzeroDigitCube (10^z*k) (t+1)=iterNonzeroDigitCube k (t+1) := by
  have eq : nonzeroDigitCube (10^z*k)=nonzeroDigitCube k := by
    unfold nonzeroDigitCube
    rw [Nat.digits_base_pow_mul (by decide) hk,List.filter_append]
    simp
  rw [iter_shift,eq,←iter_shift]

theorem descent
    (two : ∀ a b e : ℕ, let c := (2^a*3^b*7^e)^3
        iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1)
    (five : ∀ a b e : ℕ, 0<a → let c := (5^a*3^b*7^e)^3
        iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1) :
    ∀ k t : ℕ, iterNonzeroDigitCube k t=1 → iterNonzeroDigitCube k 10=1 := by
  apply collapse
  intro k hit
  rw [iter_shift] at hit ⊢
  obtain ⟨a,b,e,z,p,mem,eq⟩ := shape k
  rw [eq,zeros _ _ 9 (by rcases Finset.mem_insert.mp mem with rfl|hp <;> simp_all)] at hit
  rw [eq,zeros _ _ 8 (by rcases Finset.mem_insert.mp mem with rfl|hp <;> simp_all)]
  rcases Finset.mem_insert.mp mem with rfl|hp
  · exact two a b e hit
  · have hp5 : p=5 := Finset.mem_singleton.mp hp
    subst p
    by_cases pos : 0<a
    · exact five a b e pos hit
    · have zero : a=0 := by omega
      subst a
      simpa using two 0 b e (by simpa using hit)

/-- Every product of decimal digits can be constructed by appending those digits. -/
private theorem realize (L : List ℕ) (range : ∀ d∈L,0<d ∧ d<10) :
    ∃ n : ℕ, 0<n ∧ ((Nat.digits 10 n).filter (fun d => d≠0)).prod=L.prod := by
  induction L with
  | nil => exact ⟨1,by decide,by decide⟩
  | cons d ds ih =>
    obtain ⟨n,pos,eq⟩ := ih (fun k mem => range k (by simp [mem]))
    obtain ⟨dpos,dl⟩ := range d (by simp)
    refine ⟨10*n+d,by omega,?_⟩
    rw [Nat.digits_def' (by decide) (show 0<10*n+d by omega)]
    have lo : (10*n+d)%10=d := by omega
    have hi : (10*n+d)/10=n := by omega
    simp only [lo,hi,List.filter_cons,decide_eq_true dpos.ne',if_true,List.prod_cons,eq]

theorem necessary (original : type_of% @OMA.S_oeis_a351876.main)
    (p a b e : ℕ) (hp : p=2 ∨ p=5) :
    let c := (p^a*3^b*7^e)^3
    iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1 := by
  dsimp only
  let L := List.replicate a p ++ List.replicate b 3 ++ List.replicate e 7
  have bounds : ∀ d∈L,0<d ∧ d<10 := by
    intro d mem
    simp only [L,List.mem_append,List.mem_replicate] at mem
    rcases mem with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩ <;> omega
  obtain ⟨n,_,eq⟩ := realize L bounds
  have val : nonzeroDigitCube n=(p^a*3^b*7^e)^3 := by
    unfold nonzeroDigitCube
    rw [eq]
    simp [L,Nat.mul_assoc]
  intro hit
  obtain ⟨t,small,h⟩ := original n ⟨11,by decide,by rw [iter_shift,val];exact hit⟩
  have hb := persist h (10-t)
  rw [show t+(10-t)=10 by omega,iter_shift,val] at hb
  exact hb

/-- The ten-step bound, if true, is optimal. -/
theorem sharp : iterNonzeroDigitCube 55 10=1 ∧ iterNonzeroDigitCube 55 9≠1 := by decide +kernel

end OMA.DigitCube


namespace OMA.R_oeis_a351876_R1
open OMA.S_oeis_a351876

/-- A cube whose decimal digit product has no remaining factor of five after
removing powers of ten. Only the exponents and two fixed iterates remain. -/
def H1 : Prop := ∀ a b e : ℕ, let c := (2^a*3^b*7^e)^3
    iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1

/-- The other normalized cubes have a positive power of five and no two. -/
def H2 : Prop := ∀ a b e : ℕ, 0<a → let c := (5^a*3^b*7^e)^3
    iterNonzeroDigitCube c 10=1 → iterNonzeroDigitCube c 9=1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351876.main := by
  intro two five n hit
  obtain ⟨t,_,eq⟩ := hit
  exact ⟨10,le_rfl,OMA.DigitCube.descent two five n t eq⟩
end OMA.R_oeis_a351876_R1
