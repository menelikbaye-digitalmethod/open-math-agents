import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1

/-! For an odd prime dyadic exponent a, split the odd seed at (2^a+1)/3.
In the prime case its successor replaces the original seed by 2^(a-2)+1.
In the composite case the two nontrivial factors admit disjoint successor
components, with at least one component using at most two powers of three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1
open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 9 ≤ a → Odd a → a.Prime →
    ((2^a+1)/3).Prime → a % 486 ≠ 245 →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}: Finset ℕ)) →
    (2^(a-2)+1)*(∏ p ∈ P, (p+1)) = 2^(a-9)*243*(∏ p ∈ P, p) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (a x y C D : ℕ) (L R : Finset ℕ), 9 ≤ a → Odd a → a.Prime →
    1 < x → 1 < y → 2^a+1 = 3*(x*y) → Disjoint L R →
    (∀ p ∈ L ∪ R, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}: Finset ℕ)) →
    C*D = 2^(a-7)*81 → (¬27 ∣ C ∨ ¬27 ∣ D) →
    x*(∏ p ∈ L, (p+1)) = C*(∏ p ∈ L, p) →
    y*(∏ p ∈ R, (p+1)) = D*(∏ p ∈ R, p) → a ≤ A

theorem no_three (k : ℕ) (P : Finset ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p) : ¬3 ∣ 2^k*(∏p∈P,p) := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h|h
  · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,h⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have := (pr p hp).1.eq_one_or_self_of_dvd 3 h
    have := (pr p hp).2
    omega

theorem residue {a q : ℕ} (eq : 2^a+1=3*q)
    (h : ¬243 ∣ q+1) : a%486 ≠ 245 := by
  intro rem
  have ea : a=486*(a/486)+245 := by omega
  have cycle : Nat.ModEq 729 (2^486) 1 := by decide +kernel
  have base : Nat.ModEq 729 (2^245) 725 := by decide +kernel
  have z := (cycle.pow (a/486)).mul base
  have v : (2^a)%729=725 := by
    rw [ea,pow_add,pow_mul]
    simpa [Nat.ModEq] using z
  exact h (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H3 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 9 (max A B),?_⟩
  intro n perfect kernel seven _ ha
  let a := padicValNat 2 n
  change Odd a ∧ a.Prime at ha
  change a ≤ _
  by_cases large : 9 ≤ a
  · obtain ⟨P,pr,bal⟩ := SevenComponents.stripped perfect kernel seven
    change (2^a+1)*256*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at bal
    let q := (2^a+1)/3
    have dv : 3 ∣ 2^a+1 := by simpa using ha.1.nat_add_dvd_pow_add_pow 2 1
    have eq : 2^a+1=3*q := (Nat.mul_div_cancel' dv).symm
    have bigpow : 512 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) large
    have bigq : 3 < q := by omega
    have sh : 2^(a+1) = 256*2^(a-7) := by
      conv_lhs => rw [show a+1=8+(a-7) by omega,pow_add]
      rfl
    have norm : q*(∏p∈P,(p+1))=2^(a-7)*81*(∏p∈P,p) := by
      rw [eq,sh] at bal
      apply Nat.eq_of_mul_eq_mul_left (n:=768) (by decide)
      linear_combination bal
    by_cases isprime : q.Prime
    · have div : q ∣ 2^(a-7)*81*(∏p∈P,p) := norm ▸ dvd_mul_right _ _
      have mem : q ∈ P := by
        rcases isprime.dvd_mul.mp div with h|h
        · rcases isprime.dvd_mul.mp h with h|h
          · have := isprime.dvd_of_dvd_pow h
            have := Nat.le_of_dvd (by decide : 0<2) this
            omega
          · change q ∣ 3^4 at h
            have := isprime.dvd_of_dvd_pow h
            have := Nat.le_of_dvd (by decide : 0<3) this
            omega
        · obtain ⟨p,hp,h⟩ := (isprime.prime.dvd_finsetProd_iff _).mp h
          have same := ((pr p hp).1.eq_one_or_self_of_dvd q h).resolve_left isprime.ne_one
          simpa [same] using hp
      let T := P.erase q
      have props (p) (hp:p∈T) := pr p (mem_of_mem_erase hp)
      rw [←mul_prod_erase P (fun p:ℕ=>p+1) mem,←mul_prod_erase P (fun p:ℕ=>p) mem] at norm
      have nxt : (q+1)*(∏p∈T,(p+1))=2^(a-7)*81*(∏p∈T,p) := by
        apply Nat.eq_of_mul_eq_mul_left isprime.pos
        dsimp [T]
        linear_combination norm
      have forbid : ¬243 ∣ q+1 := by
        intro bad
        have d := bad.trans (dvd_mul_right (q+1) (∏p∈T,(p+1)))
        rw [nxt] at d
        have dd : 81*3 ∣ 81*(2^(a-7)*(∏p∈T,p)) := by
          change 243 ∣ 81*(2^(a-7)*(∏p∈T,p))
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using d
        exact no_three _ _ (fun p hp=>⟨(props p hp).1,(props p hp).2.1⟩)
          (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) dd)
      have ea : 2^a = 4*2^(a-2) := by
        conv_lhs => rw [show a=2+(a-2) by omega,pow_add]
        rfl
      have eq2 : 3*(q+1)=4*(2^(a-2)+1) := by omega
      have sh2 : 2^(a-7)=4*2^(a-9) := by
        rw [show a-7=2+(a-9) by omega,pow_add]
        rfl
      have second : (2^(a-2)+1)*(∏p∈T,(p+1))=2^(a-9)*243*(∏p∈T,p) := by
        rw [sh2] at nxt
        have scaled := congrArg (fun x:ℕ=>3*x) nxt
        change 3*((q+1)*_) = _ at scaled
        rw [←mul_assoc,eq2] at scaled
        apply Nat.eq_of_mul_eq_mul_left (n:=4) (by decide)
        linear_combination scaled
      have := hA a T large ha.1 ha.2 isprime (residue eq forbid) props second
      omega
    · obtain ⟨x,dvd,xlo,xlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤q)).mp isprime
      obtain ⟨y,ey⟩ := dvd
      have ylo : 1<y := by
        by_contra! h
        rcases (by omega : y=0 ∨ y=1) with hy|hy <;> rw [hy] at ey <;> simp at ey <;> omega
      have normalized : x*y*(∏p∈P,(p+1))= (2^(a-7)*81)*(∏p∈P,p) := by simpa [←ey] using norm
      obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := SevenComponents.partition_source P x y _
        (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) normalized
      have low : ¬27 ∣ C ∨ ¬27 ∣ D := by
        by_contra! bad
        have both := Nat.mul_dvd_mul bad.1 bad.2
        rw [cd] at both
        have dd : 81*9 ∣ 81*2^(a-7) := by
          change 27*27 ∣ 81*2^(a-7)
          simpa only [Nat.mul_comm] using both
        have nine := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) dd
        have zz := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3∣9).trans nine)
        exact (by decide : ¬3∣2) zz
      have := hB a x y C D L R large ha.1 ha.2 xlo ylo (eq.trans (by rw [ey])) dis
        (by simpa [un] using pr) cd low left right
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1
