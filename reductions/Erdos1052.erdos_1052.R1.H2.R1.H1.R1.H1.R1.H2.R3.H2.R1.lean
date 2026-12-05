import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
# Ternary costs for the exponent-13 residual balance

The constant 19683/16384 comes from the balanced eight-prime component in
@npnelson's PR #41677. Allocation to separate source factors uses the method
of @RGerhardt-Pressmind's PRs #45660 and #48327. This file verifies the finite
arithmetic and the impossibility of three over-dyadic pools.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1

open Finset

private theorem checked_costs : ∀ c : Fin 10, ∀ k : Fin 15,
    31 * 2 ^ (k : ℕ) ≤ 32 * 3 ^ (c : ℕ) →
    32 * 16384 * 3 ^ (c : ℕ) ≤ 33 * 19683 * 2 ^ (k : ℕ) →
    ((c : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 7 ∨ (c : ℕ) = 9 := by
  decide +kernel

theorem near_dyadic_cost {h c d : ℕ} (budget : c ≤ 9)
    (lo : 31 * 2 ^ d ≤ 32 * (2 ^ h * 3 ^ c))
    (hi : 32 * 16384 * (2 ^ h * 3 ^ c) ≤ 33 * 19683 * 2 ^ d) :
    (c = 0 ∧ h = d) ∨ c = 2 ∨ c = 7 ∨ c = 9 := by
  have posThree : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by decide)
  have hle : h ≤ d := by
    by_contra! hh
    have up : 2 ^ (d + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at up
    have big := up.trans (Nat.le_mul_of_pos_right (2 ^ h) (by omega : 0 < 3 ^ c))
    have contrap : (32 * 16384 * 2) * 2 ^ d ≤ (33 * 19683) * 2 ^ d := by
      have m := (Nat.mul_le_mul_left (32 * 16384) big).trans hi
      simpa only [mul_assoc, mul_comm, mul_left_comm] using m
    have bad := Nat.le_of_mul_le_mul_right contrap (by positivity)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have lo' : 31 * 2 ^ k ≤ 32 * 3 ^ c := by
    rw [hk, pow_add] at lo
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using lo
  have hi' : 32 * 16384 * 3 ^ c ≤ 33 * 19683 * 2 ^ k := by
    rw [hk, pow_add] at hi
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hi
  have klt : k < 15 := by
    by_contra! h
    have kp : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    have cp : 3 ^ c ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) budget
    have fail := ((Nat.mul_le_mul_left 31 kp).trans lo').trans (Nat.mul_le_mul_left 32 cp)
    norm_num at fail
  have cases := checked_costs ⟨c, by omega⟩ ⟨k, klt⟩ lo' hi'
  rcases cases with ⟨hc, rfl⟩ | hc | hc | hc
  · exact Or.inl ⟨hc, by omega⟩
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))

theorem three_positive_costs_contradiction {a b c d : ℕ} (total : a+b+c+d=9)
    (ha : a=2 ∨ a=7 ∨ a=9) (hb : b=2 ∨ b=7 ∨ b=9) (hc : c=2 ∨ c=7 ∨ c=9)
    (hd : d=0 ∨ d=2 ∨ d=7 ∨ d=9) : False := by
  omega

private lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*3^e) :
    ∃ i j i' j' : ℕ, U=2^i*3^j ∧ V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*3^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*3^j)
  calc (2^i*3^j)*V = 2^b*3^e := E
       _ = (2^i*3^j)*(2^(b-i)*3^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

private lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*3^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*3^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠3 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV

private theorem weight_one_le {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    1 ≤ (∏ p ∈ P, ((p : ℚ) + 1) / p) := by
  apply Finset.one_le_prod
  intro p hp
  apply (le_div_iff₀ (by exact_mod_cast (pr p hp).pos)).2
  linarith

private theorem weight_le_of_subset {P Q : Finset ℕ} (sub : P ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime) : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ (∏ p ∈ Q, ((p : ℚ) + 1) / p) := by
  have sd := weight_one_le (P := Q \ P) (fun p hp => pr p (Finset.sdiff_subset hp))
  have hp := weight_one_le (P := P) fun p hp => pr p (sub hp)
  have split : (∏ p ∈ Q, ((p : ℚ) + 1) / p) = (∏ p ∈ Q \ P, ((p : ℚ) + 1) / p) * (∏ p ∈ P, ((p : ℚ) + 1) / p) := by
    exact (Finset.prod_sdiff sub).symm
  rw [split]
  nlinarith

private theorem weight_of_balance {P : Finset ℕ} {D h c : ℕ}
    (pr : ∀ p ∈ P, p.Prime) (dpos : 0 < D)
    (bal : D * (∏ p ∈ P, (p+1)) = 2^h * 3^c * (∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) = ((2 ^ h * 3 ^ c : ℕ) : ℚ) / D := by
  have pp : 0 < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have bp : (D : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
      ((2^h * 3^c : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ℚ)) bal
  rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt pp) (by exact_mod_cast dpos.ne')]
  linarith

private theorem pool_cost {P : Finset ℕ} {D h c d : ℕ}
    (pr : ∀ p ∈ P, p.Prime)
    (bal : D * (∏ p ∈ P, (p+1)) = 2^h * 3^c * (∏ p ∈ P, p))
    (budget : c ≤ 9) (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384)
    (nearLo : 31 * 2^d ≤ 32*D) (nearHi : 32*D ≤ 33 * 2^d) :
    (c = 0 ∧ D ≤ 2^d) ∨ c = 2 ∨ c = 7 ∨ c = 9 := by
  have dpos : 0 < D := by
    have : 0 < 31 * 2^d := by positivity
    omega
  have lower := weight_one_le pr
  rw [weight_of_balance pr dpos bal] at lower upper
  have lowBound : D ≤ 2^h * 3^c := by
    have hh := (le_div_iff₀ (by exact_mod_cast dpos : (0:ℚ) < D)).mp lower
    exact_mod_cast (show (D : ℚ) ≤ ((2^h * 3^c : ℕ) : ℚ) by simpa using hh)
  have hiBound : 16384 * (2^h * 3^c) ≤ 19683*D := by
    have hh := (div_le_iff₀ (by exact_mod_cast dpos : (0:ℚ) < D)).mp upper
    exact_mod_cast (show (16384 : ℚ) * ((2^h * 3^c : ℕ) : ℚ) ≤ 19683*(D : ℚ) by linarith)
  have lo := nearLo.trans (Nat.mul_le_mul_left 32 lowBound)
  have hi : 32 * 16384 * (2^h * 3^c) ≤ 33 * 19683 * 2^d := by
    have t := (Nat.mul_le_mul_left 32 hiBound).trans
      (show 32 * (19683 * D) ≤ 33 * 19683 * 2^d by
         simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 19683 nearHi)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using t
  rcases near_dyadic_cost budget lo hi with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, by simpa using lowBound⟩
  · exact Or.inr h

theorem four_pool_obstruction {P : Finset ℕ} {U V W T b dU dV dW dT : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : U * (V * (W * T)) * (∏ p ∈ P, (p+1)) =
          2^b * 3^9 * (∏ p ∈ P, p))
    (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384)
    (loU : 31 * 2^dU ≤ 32*U) (hiU : 32*U ≤ 33 * 2^dU)
    (loV : 31 * 2^dV ≤ 32*V) (hiV : 32*V ≤ 33 * 2^dV)
    (loW : 31 * 2^dW ≤ 32*W) (hiW : 32*W ≤ 33 * 2^dW)
    (loT : 31 * 2^dT ≤ 32*T) (hiT : 32*T ≤ 33 * 2^dT)
    (overU : 2^dU < U) (overV : 2^dV < V) (overW : 2^dW < W) : False := by
  obtain ⟨X,hX,i,j,i',j',bx,restB,_,s1⟩ := allocation pr bal
  let remB := P \ X
  have subB : remB ⊆ P := Finset.sdiff_subset
  obtain ⟨Y,hY,k,l,k',l',by',restC,_,s2⟩ :=
    allocation (P := remB) (fun p hp => pr p (subB hp)) restB
  let remC := remB \ Y
  have subC : remC ⊆ P := Finset.sdiff_subset.trans subB
  obtain ⟨Z,hZ,m,n,m',n',bz,bt,_,s3⟩ :=
    allocation (P := remC) (fun p hp => pr p (subC hp)) restC
  have pool {Q : Finset ℕ} {D h c d : ℕ} (sub : Q ⊆ P)
      (bQ : D * (∏ p ∈ Q,(p+1)) = 2^h*3^c*(∏ p ∈ Q,p)) (hc : c ≤ 9)
      (lo : 31 * 2^d ≤ 32*D) (hi : 32*D ≤ 33 * 2^d) :
      (c = 0 ∧ D ≤ 2^d) ∨ c = 2 ∨ c = 7 ∨ c = 9 :=
    pool_cost (fun p hp => (pr p (sub hp)).1) bQ hc
      ((weight_le_of_subset sub fun p hp => (pr p hp).1).trans upper) lo hi
  have pU := (pool hX bx (by omega) loU hiU).resolve_left (fun h => (not_le_of_gt overU) h.2)
  have pV := (pool (hY.trans subB) by' (by omega) loV hiV).resolve_left (fun h => (not_le_of_gt overV) h.2)
  have pW := (pool (hZ.trans subC) bz (by omega) loW hiW).resolve_left (fun h => (not_le_of_gt overW) h.2)
  have pT := pool (Finset.sdiff_subset.trans subC) bt (by omega) loT hiT
  exact three_positive_costs_contradiction (by omega) pU pV pW (pT.imp And.left id)


-- H1: odd binary exponent.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({2, 4, 6, 9, 11, 16, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    Odd (padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: even binary exponent with a restricted seed factorization.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({2, 4, 6, 9, 11, 16, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    Even (padicValNat 2 n) →
    (∀ s m : ℕ, 8 ≤ s → Odd m → padicValNat 2 n = s*m →
      m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q)) →
    padicValNat 2 n ≤ A

-- H3: a squarefree seed with a more complicated odd part splits into
-- three factors strictly exceeding their powers of 2, plus a complement.
def H3 : Prop :=
  ∀ s m : ℕ, 8 ≤ s → Odd m → Squarefree (2^(s*m)+1) →
    ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q)) →
    ∃ U V W T dU dV dW dT : ℕ, U * (V * (W * T)) = 2^(s*m)+1 ∧
      31 * 2^dU ≤ 32*U ∧ 32*U ≤ 33 * 2^dU ∧
      31 * 2^dV ≤ 32*V ∧ 32*V ≤ 33 * 2^dV ∧
      31 * 2^dW ≤ 32*W ∧ 32*W ≤ 33 * 2^dW ∧
      31 * 2^dT ≤ 32*T ∧ 32*T ≤ 33 * 2^dT ∧
      2^dU < U ∧ 2^dV < V ∧ 2^dW < W

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3 (setup3 strip_subset3)

private theorem saturated {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (thirteen : n.factorization 3 = 13)
    (forced : ∀ p ∈ ({5,7,13,17,19,103,617,398581} : Finset ℕ), p ∣ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
      (2 ^ padicValNat 2 n + 1) * 2^15 * (∏ p ∈ P, (p+1)) =
        2 ^ (padicValNat 2 n + 1) * 3^9 * (∏ p ∈ P, p) := by
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let F : Finset ℕ := {5,7,13,17,19,103,617,398581}
  obtain ⟨hQ, h3, eq⟩ := setup3 perfect unique
  change (∀ p ∈ Q, p.Prime ∧ p ≠ 2) at hQ
  change 3 ∉ Q at h3
  change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * (∏ p ∈ Q, (p+1)) =
    2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * (∏ p ∈ Q, p) at eq
  have primes : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have sub : F ⊆ Q := by
    intro p hp
    obtain ⟨pr, no2, no3⟩ := primes p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨no2, Nat.mem_primeFactors.mpr ⟨pr, forced p hp, perfect.2.ne'⟩⟩,
       by simpa using no3⟩
  rw [thirteen] at eq
  have stripped := strip_subset3 sub eq
  have plusOne : (∏ p ∈ F, (p+1)) = 6197424864583680 := by decide +kernel
  have prodF : (∏ p ∈ F, p) = 3722655948517415 := by decide +kernel
  rw [plusOne, prodF] at stripped
  refine ⟨Q \ F, fun p hp => ⟨(hQ p (Finset.sdiff_subset hp)).1,
    (hQ p (Finset.sdiff_subset hp)).2, fun e => h3 (e ▸ Finset.sdiff_subset hp)⟩, ?_⟩
  have stripped' : (2 ^ padicValNat 2 n + 1) * 2^15 * (∏ p ∈ Q \ F, (p+1)) =
        2 ^ (padicValNat 2 n + 1) * 3^9 * (∏ p ∈ Q \ F, p) := by
    nlinarith only [stripped]
  exact stripped'

private theorem saturated_weight {a : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384 := by
  rw [weight_of_balance pr (by positivity) bal]
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  norm_num [pow_succ]
  linarith

private theorem no_three_over_dyadic {a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
    {U V W T dU dV dW dT : ℕ}
    (factor : U * (V * (W * T)) = 2^a+1)
    (loU : 31 * 2^dU ≤ 32*U) (hiU : 32*U ≤ 33 * 2^dU)
    (loV : 31 * 2^dV ≤ 32*V) (hiV : 32*V ≤ 33 * 2^dV)
    (loW : 31 * 2^dW ≤ 32*W) (hiW : 32*W ≤ 33 * 2^dW)
    (loT : 31 * 2^dT ≤ 32*T) (hiT : 32*T ≤ 33 * 2^dT)
    (overU : 2^dU < U) (overV : 2^dV < V) (overW : 2^dW < W) : False := by
  have scaled : U * (V * (W * (2^15*T))) * (∏ p ∈ P,(p+1)) =
     2^(a+1)*3^9*(∏ p ∈ P,p) := by
    rw [← factor] at bal
    simpa only [mul_assoc, mul_left_comm, mul_comm] using bal
  have scaleLo : 31 * 2^(dT+15) ≤ 32*(2^15*T) := by
    rw [pow_add]
    linarith only [loT]
  have scaleHi : 32*(2^15*T) ≤ 33 * 2^(dT+15) := by
    rw [pow_add]
    linarith only [hiT]
  exact four_pool_obstruction pr scaled (saturated_weight (fun p hp => (pr p hp).1) bal)
    loU hiU loV hiV loW hiW scaleLo scaleHi overU overV overW

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem even_seed_squarefree {a : ℕ} {P : Finset ℕ}
    (evenA : Even a) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p)) :
    Squarefree (2^a+1) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hd
  have dp : p ∣ 2^a+1 := (dvd_mul_right p p).trans hd
  by_cases eq2 : p = 2
  · subst p
    by_cases zero : a = 0
    · subst a
      norm_num at hd
    · exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 zero)).mp dp)
  by_cases eq3 : p = 3
  · subst p
    have hZ := (ZMod.natCast_eq_zero_iff _ _).mpr dp
    push_cast at hZ
    obtain ⟨b, hb⟩ := evenA
    rw [hb, ←two_mul, pow_mul] at hZ
    rw [show (2 : ZMod 3)^2 = 1 by decide, one_pow] at hZ
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hZ
  have exclude := (facts (N := ({3} : Finset ℕ))
    (fun q hq => ⟨(pr q hq).1, (pr q hq).2.1⟩)
    (prime_dvd_prime_pow (e := 9) Nat.prime_three) bal).2.2.2.2.1
  exact exclude p hp eq2 (by simpa using eq3) hd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨O,hO⟩ ⟨E,hE⟩ hshape
  refine ⟨max O E, ?_⟩
  intro n perfect unique thirteen sieve forced c1 c2 c3
  rcases Nat.even_or_odd (padicValNat 2 n) with he | ho
  · have hn := hE n perfect unique thirteen sieve forced c1 c2 c3 he
    apply (hn ?_).trans (le_max_right O E)
    intro s m hs om expEq
    by_contra off
    obtain ⟨P,pr,bal⟩ := saturated perfect unique thirteen forced
    have squarefree := even_seed_squarefree he pr bal
    rw [expEq] at squarefree bal
    obtain ⟨U,V,W,T,dU,dV,dW,dT,fact,loU,hiU,loV,hiV,loW,hiW,loT,hiT,overU,overV,overW⟩ :=
      hshape s m hs om squarefree off
    exact no_three_over_dyadic pr bal fact loU hiU loV hiV loW hiW loT hiT overU overV overW
  · exact (hO n perfect unique thirteen sieve forced c1 c2 c3 ho).trans (le_max_left O E)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1
