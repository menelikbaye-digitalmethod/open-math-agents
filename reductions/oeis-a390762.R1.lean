import OMAStatements.S_oeis_a390762
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction

namespace OMA.R_oeis_a390762_R1

open OMA.S_oeis_a390762

/-- Finite positive test for integral diagonal forms, the diagonal quaternary
specialization of the Conway–Schneeberger Fifteen Theorem. -/
def H1 : Prop := ∀ b c d : ℕ, 0 < b → 0 < c → 0 < d →
  (∀ n : Fin 16, ∃ w x y z : ℕ, n.val = w^2+b*x^2+c*y^2+d*z^2) →
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w^2+b*x^2+c*y^2+d*z^2

/-- In some box, doubling the modulus loses at most a polynomial factor
in the dyadic level, up to the first levels above the size of the form. -/
def H2 : Prop := ∃ C : ℕ, ∀ b c d : ℕ, (b,c,d) ∈ triples → ∀ n > 15,
  (∀ m : ℕ, 0 < m → ∃ w x y z : ℕ, InS w ∧ InS x ∧ InS y ∧ InS z ∧
    w^2+b*x^2+c*y^2+d*z^2 ≡ n [MOD m]) →
  ∃ B k : ℕ, n < 2^k ∧ (1+b+c+d)*B^2 < 2^k ∧
    let P := (Finset.range (B+1)).filter fun w => w = 0 ∨ (2*w+1).Prime
    let box := P ×ˢ (P ×ˢ (P ×ˢ P))
    let A := fun j : ℕ => box.filter fun v =>
      v.1^2+b*v.2.1^2+c*v.2.2.1^2+d*v.2.2.2^2 ≡ n [MOD 2^j]
    ∀ j < k, (A j).card ≤ C*(j+1)^2*(A (j+1)).card

lemma inS_iff (w : ℕ) : InS w ↔ w = 0 ∨ (2*w+1).Prime := by
  constructor
  · rintro ⟨p, rfl | ⟨hp, k, hk⟩, hw⟩
    · left
      omega
    · right
      have : 2*w+1=p := by omega
      rwa [this]
  · rintro (rfl | hp)
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨hp, w, by omega⟩, by omega⟩

/-- Choose a sign independently at each prime power so that the shifted
linear form is a unit without changing the square. -/
lemma unit_square_class (m x : ℕ) (hm : 0 < m) :
    ∃ r : ℕ, (2*r+1).Coprime m ∧ r^2 ≡ x^2 [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    cases e with
    | zero => exact ⟨x, by simp, Nat.ModEq.rfl⟩
    | succ k =>
      let M := p^(k+1)
      by_cases good : ¬ p ∣ 2*x+1
      · exact ⟨x, (hp.coprime_iff_not_dvd.mpr good).symm.pow_right _, Nat.ModEq.rfl⟩
      push Not at good
      let r := (M-1)*x
      have mpos : 0 < M := pow_pos hp.pos _
      have sum : r+x=M*x := by
        change (M-1)*x+x=M*x
        rw [← Nat.succ_mul, show (M-1).succ = M by omega]
      have pd : p ∣ M := dvd_pow_self p (by omega)
      have unit : ¬ p ∣ 2*r+1 := by
        intro bad
        have both : p ∣ 2*(M*x)+2 := by
          rw [← sum, show 2*(r+x)+2 = (2*r+1)+(2*x+1) by ring]
          exact dvd_add bad good
        have two : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left pd x) 2)).mp both
        have peq := ((Nat.dvd_prime Nat.prime_two).mp two).resolve_left hp.ne_one
        rw [peq] at good
        omega
      refine ⟨r, (hp.coprime_iff_not_dvd.mpr unit).symm.pow_right _, ?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
      have hsum : (r : ZMod M)+x=0 := by
        rw [← Nat.cast_add, sum, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have neg : (r : ZMod M) = -x := by linear_combination hsum
      push_cast
      rw [neg, neg_sq]
  | coprime a b ha hb hab ia ib =>
    obtain ⟨u, hu, su⟩ := ia (by omega)
    obtain ⟨v, hv, sv⟩ := ib (by omega)
    obtain ⟨r, ru, rv⟩ := Nat.chineseRemainder hab u v
    exact ⟨r, Nat.coprime_mul_iff_right.mpr
      ⟨((ru.mul_left 2).add_right 1).gcd_eq.trans hu,
       ((rv.mul_left 2).add_right 1).gcd_eq.trans hv⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
        ⟨(ru.pow 2).trans su, (rv.pow 2).trans sv⟩⟩

/-- The prime itself may be taken above any prescribed bound. -/
lemma square_lift (m x L : ℕ) (hm : 0 < m) :
    ∃ s : ℕ, L < 2*s+1 ∧ (2*s+1).Prime ∧ s^2 ≡ x^2 [MOD m] := by
  obtain ⟨r, unit, sq⟩ := unit_square_class m x hm
  have odd : Odd (2*r+1) := ⟨r, by omega⟩
  obtain ⟨p, bound, prime, cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max 2 L)
    (q:=2*m) (a:=2*r+1) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨odd.coprime_two_right, unit⟩)
  obtain ⟨s, hs⟩ := prime.odd_of_ne_two (by omega)
  have pp : p=2*s+1 := by omega
  rw [pp] at cong
  have cancel : 2*s ≡ 2*r [MOD 2*m] := Nat.ModEq.add_right_cancel' 1 cong
  exact ⟨s, by omega, pp ▸ prime, ((Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) cancel).pow 2).trans sq⟩

lemma restricted_local (b c d n : ℕ)
    (ordinary : ∃ w x y z : ℕ, n=w^2+b*x^2+c*y^2+d*z^2) (m : ℕ) (hm : 0 < m) :
    ∃ w x y z : ℕ, InS w ∧ InS x ∧ InS y ∧ InS z ∧
      w^2+b*x^2+c*y^2+d*z^2 ≡ n [MOD m] := by
  obtain ⟨w,x,y,z,rfl⟩ := ordinary
  obtain ⟨w',_,pw,cw⟩ := square_lift m w 2 hm
  obtain ⟨x',_,px,cx⟩ := square_lift m x 2 hm
  obtain ⟨y',_,py,cy⟩ := square_lift m y 2 hm
  obtain ⟨z',_,pz,cz⟩ := square_lift m z 2 hm
  exact ⟨w',x',y',z',(inS_iff _).mpr (.inr pw),(inS_iff _).mpr (.inr px),
    (inS_iff _).mpr (.inr py),(inS_iff _).mpr (.inr pz),
    ((cw.add (cx.mul_left b)).add (cy.mul_left c)).add (cz.mul_left d)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma finite_test : ∀ v ∈ triples, ∀ n : Fin 16, ∃ w x y z : Fin 4,
    n.val = w.val^2+v.1*x.val^2+v.2.1*y.val^2+v.2.2*z.val^2 := by decide +kernel

lemma small_case {b c d : ℕ} (h : (b,c,d) ∈ triples) (n : Fin 16) :
    ∃ w x y z : ℕ, InS w ∧ InS x ∧ InS y ∧ InS z ∧ n.val=w^2+b*x^2+c*y^2+d*z^2 := by
  obtain ⟨w,x,y,z,eq⟩ := finite_test _ h n
  have allS (i : Fin 4) : InS i.val := (inS_iff _).mpr ((by decide :
    ∀ j : Fin 4, j.val = 0 ∨ (2*j.val+1).Prime) i)
  exact ⟨_,_,_,_,allS w,allS x,allS y,allS z,eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390762.main := by
  rintro fifteen ⟨C, loss⟩ b c d coeff n
  by_cases small : n < 16
  · exact small_case coeff ⟨n,small⟩
  have pos : 0 < b ∧ 0 < c ∧ 0 < d := (by decide :
    ∀ v ∈ triples, 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2) _ coeff
  have ordinary := fifteen b c d pos.1 pos.2.1 pos.2.2 (fun t => by
    obtain ⟨w,x,y,z,_,_,_,_,eq⟩ := small_case coeff t
    exact ⟨w,x,y,z,eq⟩) n
  obtain ⟨B,k,nk,bk,bound⟩ := loss b c d coeff n (by omega) (restricted_local b c d n ordinary)
  let P := (Finset.range (B+1)).filter fun w => w=0 ∨ (2*w+1).Prime
  let A := fun j : ℕ => (P ×ˢ (P ×ˢ (P ×ˢ P))).filter fun v =>
    v.1^2+b*v.2.1^2+c*v.2.2.1^2+d*v.2.2.2^2 ≡ n [MOD 2^j]
  change ∀ j < k, (A j).card ≤ C*(j+1)^2*(A (j+1)).card at bound
  have positive (j : ℕ) (hj : j ≤ k) : 0 < (A j).card := by
    induction j with
    | zero =>
      apply Finset.card_pos.mpr
      exact ⟨(0,0,0,0), by simp [A,P,Nat.ModEq,Nat.mod_one]⟩
    | succ j ih =>
      have prev := ih (by omega)
      have le := bound j (by omega)
      by_contra! z
      rw [show (A (j+1)).card=0 by omega, Nat.mul_zero] at le
      omega
  obtain ⟨⟨w,x,y,z⟩,mem⟩ := Finset.card_pos.mp (positive k le_rfl)
  obtain ⟨members,cong⟩ := Finset.mem_filter.mp mem
  simp only [Finset.mem_product] at members
  have props {i : ℕ} (hi : i ∈ P) : i ≤ B ∧ InS i := by
    obtain ⟨range,adm⟩ := Finset.mem_filter.mp hi
    exact ⟨by have := Finset.mem_range.mp range; omega, (inS_iff i).mpr adm⟩
  obtain ⟨hw,sw⟩ := props members.1
  obtain ⟨hx,sx⟩ := props members.2.1
  obtain ⟨hy,sy⟩ := props members.2.2.1
  obtain ⟨hz,sz⟩ := props members.2.2.2
  have cap : w^2+b*x^2+c*y^2+d*z^2 ≤ (1+b+c+d)*B^2 := by
    calc
      _ ≤ B^2+b*B^2+c*B^2+d*B^2 := by gcongr
      _ = _ := by ring
  exact ⟨w,x,y,z,sw,sx,sy,sz,(cong.eq_of_lt_of_lt (cap.trans_lt bk) nk).symm⟩

end OMA.R_oeis_a390762_R1
