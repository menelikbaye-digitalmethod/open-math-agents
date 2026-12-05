import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2

/-! The binary contribution after removing the eight prescribed simple primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R3
open scoped BigOperators Classical
private theorem mem_binaryDescendants {a p : ℕ} {P : Finset ℕ} :
    p ∈ (P.filter (fun s => (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r s))) ↔ p ∈ P ∧ (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p) := by
  classical
  simp

private theorem descendant_parent {a p : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) :
    p ∣ 2 ^ a + 1 ∨ ∃ q ∈ P, (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) ∧ p ∣ q + 1 := by
  obtain ⟨r, hr, hd, path⟩ := h
  cases path with
  | refl => exact Or.inl hd
  | tail pre edge =>
    rename_i q
    have hq : q ∈ P := by
      cases pre with
      | refl => exact hr
      | tail _ edge' => exact edge'.1
    exact Or.inr ⟨q, hq, ⟨r, hr, hd, pre⟩, edge.2⟩

private theorem descendant_next {a p q : ℕ} {P : Finset ℕ}
    (h : (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r p)) (hq : q ∈ P) (hd : q ∣ p+1) :
    (∃ r ∈ P, r ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun x y => y ∈ P ∧ y ∣ x + 1) r q) := by
  obtain ⟨r, hr, hrd, path⟩ := h
  exact ⟨r, hr, hrd, path.tail ⟨hq, hd⟩⟩

theorem residual_window {a K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hKK : K < K')
    (hL : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*K'*(∏p ∈ P,(p+1)) = 2^(a+1)*K*(∏p ∈ P,p)) :
    let Q := P \ {3,5,7,19,31,223,991,1783}
    let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
      Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
    let X := (2^a+1)*(∏p ∈ A,(p+1))
    let Y := X / (∏p ∈ A,p)
    let i := Y.factorization 2
    let D := Y / 2^i
    D ∣ 33572107*K ∧ ¬2 ∣ D ∧ i ≤ a ∧ 2^(a-i)<D ∧ 33554432*D<33572107*2^(a-i) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ Q → r ∣ 2^a+1 → r ∣ D) := by
  classical
  let L : Finset ℕ := {3,5,7,19,31,223,991,1783}
  let Q := P \ L
  let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
  let B := Q \ A
  let X := (2^a+1)*(∏p ∈ A,(p+1))
  let Y := X / (∏p ∈ A,p)
  let i := Y.factorization 2
  let D := Y / 2^i
  have AQ : A ⊆ Q := Finset.filter_subset _ _
  have BQ : B ⊆ Q := Finset.sdiff_subset
  have QP : Q ⊆ P := Finset.sdiff_subset
  have ap := fun p (hp : p ∈ A) => (hP p (QP (AQ hp))).1
  have bp := fun p (hp : p ∈ B) => (hP p (QP (BQ hp))).1
  have xp : X ≠ 0 := by dsimp [X]; positivity
  have reach : ∀ p ∈ A, p ∣ X := by
    intro p hp
    rcases descendant_parent (mem_binaryDescendants.mp hp).2 with hd | ⟨q,hq,hr,hd⟩
    · exact hd.mul_right _
    · have mem : q ∈ A := mem_binaryDescendants.mpr ⟨hq,hr⟩
      exact (hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) mem)).mul_left _
  have ax : (∏p ∈ A,p) ∣ X :=
    (Finset.prod_dvd_prod_of_subset A X.primeFactors id (fun p hp =>
      Nat.mem_primeFactors.mpr ⟨ap p hp,reach p hp,xp⟩)).trans (Nat.prod_primeFactors_dvd X)
  have yx : Y*(∏p ∈ A,p) = X := Nat.div_mul_cancel ax
  have yp : Y ≠ 0 := by intro h; rw [h,zero_mul] at yx; exact xp yx.symm
  have dy : 2^i*D = Y := Nat.ordProj_mul_ordCompl_eq_self Y 2
  have odd : ¬2 ∣ D := Nat.not_dvd_ordCompl Nat.prime_two yp
  have dp : 0 < D := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at dy; exact yp dy.symm
  have dx : (2^i*D)*(∏p ∈ A,p) = X := by rw [dy,yx]
  have cop : D.Coprime (∏p ∈ B,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply Nat.Coprime.symm
    apply (bp p hp).coprime_iff_not_dvd.mpr
    intro hd
    have hx : p ∣ X := (hd.mul_left (2^i)).mul_right (∏p ∈ A,p) |>.trans (dvd_of_eq dx)
    have outside := (Finset.mem_sdiff.mp hp).2
    rcases (bp p hp).dvd_mul.mp hx with hr | hr
    · exact outside (mem_binaryDescendants.mpr ⟨BQ hp,p,BQ hp,hr,.refl⟩)
    · obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff (bp p hp).prime _).mp hr
      exact outside (mem_binaryDescendants.mpr ⟨BQ hp,
        descendant_next (mem_binaryDescendants.mp hq).2 (BQ hp) hpq⟩)
  have lp (f : ℕ → ℕ) : (∏p ∈ Q,f p)*(∏p ∈ L,f p) = ∏p ∈ P,f p := Finset.prod_sdiff hL
  have ab (f : ℕ → ℕ) : (∏p ∈ B,f p)*(∏p ∈ A,f p) = ∏p ∈ Q,f p := Finset.prod_sdiff AQ
  have lc : (∏p ∈ L,(p+1))*33572107 = (∏p ∈ L,p)*67108864 := by decide
  have lpos : 0 < ∏p ∈ L,p := by decide
  have apos : 0 < ∏p ∈ A,p := Finset.prod_pos fun p hp => (ap p hp).pos
  have bpos : 0 < ∏p ∈ B,p := Finset.prod_pos fun p hp => (bp p hp).pos
  have eqn : (K'*(∏p ∈ B,(p+1)))*(2^i*D)*33554432 = 2^a*(33572107*K)*(∏p ∈ B,p) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) lpos) apos)
    calc
      _ = X*K'*(∏p ∈ B,(p+1))*((∏p ∈ L,p)*67108864) := by rw [←dx]; ring
      _ = ((2^a+1)*K'*(∏p ∈ P,(p+1)))*33572107 := by rw [←lc,←lp,←ab]; dsimp [X]; ring
      _ = _ := by rw [bal,←lp,←ab,pow_succ]; ring
  have hd0 : D ∣ 2^a*(33572107*K)*(∏p ∈ B,p) := by
    rw [←eqn]; exact ((dvd_mul_left D (2^i)).mul_left _).mul_right _
  have cop2 := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left a
  have hd := cop2.symm.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right hd0)
  have dAb : (∏p ∈ A,p) ≤ ∏p ∈ A,(p+1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  have dBb : (∏p ∈ B,p) ≤ ∏p ∈ B,(p+1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  have lower : 2^a < 2^i*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏p ∈ A,p)
    rw [dx]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) apos).trans_le (Nat.mul_le_mul_left _ dAb)
  have upper : 33554432*(2^i*D) < 33572107*2^a := by
    have hk : K*(∏p ∈ B,p) < K'*(∏p ∈ B,(p+1)) :=
      (Nat.mul_lt_mul_of_pos_right hKK bpos).trans_le (Nat.mul_le_mul_left _ dBb)
    apply Nat.lt_of_mul_lt_mul_right (a:=K*(∏p ∈ B,p))
    calc
      _ < (33554432*(2^i*D))*(K'*(∏p ∈ B,(p+1))) :=
        Nat.mul_lt_mul_of_pos_left hk (by positivity)
      _ = (K'*(∏p ∈ B,(p+1)))*(2^i*D)*33554432 := by ring
      _ = _ := by rw [eqn]; ring
  have hi : i ≤ a := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ i by omega)
    rw [pow_succ] at hpow
    have hh : 2^i ≤ 2^i*D := Nat.le_mul_of_pos_right _ dp
    omega
  have poweq : (2:ℕ)^a = 2^i*2^(a-i) := by rw [←pow_add]; congr 1; omega
  rw [poweq] at lower upper
  refine ⟨hd,odd,hi,Nat.lt_of_mul_lt_mul_left lower,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    convert upper using 1 <;> ring
  · intro r pr r2 outside root
    have hx : r ∣ X := root.mul_right _
    rw [←dx] at hx
    rcases pr.dvd_mul.mp hx with hz | hs
    · exact (pr.dvd_mul.mp hz).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr
        Nat.prime_two).mp (pr.dvd_of_dvd_pow h)))
    · obtain ⟨q,hq,hr⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hs
      exact False.elim (outside ((Nat.prime_dvd_prime_iff_eq pr (ap q hq)).mp hr ▸ AQ hq))




private theorem ratio_mono {j k : ℕ} (h : j ≤ k) :
    65537^j*65536^k ≤ 65537^k*65536^j := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add]
  have hh := Nat.pow_le_pow_left (by decide : 65536 ≤ 65537) z
  calc
    _ = (65537^j*65536^j)*65536^z := by ring
    _ ≤ (65537^j*65536^j)*65537^z := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

private theorem terminal_range (t : ℕ) (ht : t ∈ ({1,19,991,1783,18829,33877,1766953,33572107} : Finset ℕ)) :
    let k := t.log2
    2^k ≤ t ∧ t*65537^2146 < 2^(k+1)*65536^2146 ∧
    (t = 1 ∨ 33572107*2^k ≤ 33554432*t) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem pure_fermat_gap {b j t : ℕ}
    (ht : t ∈ ({1,19,991,1783,18829,33877,1766953,33572107} : Finset ℕ))
    (hj : j ≤ 2146) (lo : 2^b < t*65537^j)
    (hi : 33554432*(t*65537^j) < 33572107*2^b) : t=1 ∧ j≤34 := by
  obtain ⟨le,upper,alt⟩ := terminal_range t ht
  let k := t.log2
  have powj : (65536:ℕ)^j = 2^(16*j) := by rw [pow_mul]; rfl
  have mono := Nat.pow_le_pow_left (by decide : 65536 ≤ 65537) j
  have dl : 2^(k+16*j) ≤ t*65537^j := by rw [pow_add,←powj]; exact Nat.mul_le_mul le mono
  have dh : t*65537^j < 2^(k+16*j+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=65536^2146)
    calc
      _ = t*(65537^j*65536^2146) := by ring
      _ ≤ t*(65537^2146*65536^j) := Nat.mul_le_mul_left _ (ratio_mono hj)
      _ = (t*65537^2146)*65536^j := by ring
      _ < (2^(k+1)*65536^2146)*65536^j := Nat.mul_lt_mul_of_pos_right upper (by positivity)
      _ = _ := by rw [powj,show k+16*j+1=k+1+16*j by omega,pow_add (2:ℕ) (k+1)]; ring
  have bEq : b=k+16*j := by
    have a : t*65537^j < 2^(b+1) := by rw [pow_succ]; omega
    apply Nat.le_antisymm
    · by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+16*j+1≤b by omega)
      omega
    · by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1≤k+16*j by omega)
      omega
  rw [bEq,pow_add,←powj] at hi
  have teq : t=1 := by
    rcases alt with h | h
    · exact h
    · have bad := Nat.mul_le_mul h mono
      change 33572107 * 2^k * 65536^j ≤ 33554432 * t * 65537^j at bad
      rw [mul_assoc,mul_assoc (33554432:ℕ)] at bad
      omega
  refine ⟨teq,?_⟩
  subst t
  have kz : k=0 := by decide
  simp only [kz,pow_zero,one_mul] at hi
  by_contra! bad
  have fixed : 33572107*65536^35 ≤ 33554432*65537^35 := by decide +kernel
  have contrad : 33572107*65536^j ≤ 33554432*65537^j := by
    apply (Nat.mul_le_mul_right_iff (show 0 < 65536^35 by positivity)).mp
    calc
      _ = (33572107*65536^35)*65536^j := by ring
      _ ≤ (33554432*65537^35)*65536^j := Nat.mul_le_mul_right _ fixed
      _ = 33554432*(65537^35*65536^j) := by ring
      _ ≤ 33554432*(65537^j*65536^35) := Nat.mul_le_mul_left _ (ratio_mono (by omega))
      _ = _ := by ring
  omega
/-- The arithmetic window is nonempty again at 2147, with terminal 991. -/
theorem first_terminal_example :
    let D := 991*65537^2147
    let b := 16*2147+10
    2^b < D ∧ 33554432*D < 33572107*2^b := by decide +kernel


private theorem terminal_divisors {t : ℕ} (h : t ∣ 33572107) :
    t ∈ ({1,19,991,1783,18829,33877,1766953,33572107} : Finset ℕ) := by
  rw [show 33572107=19*(991*1783) by decide] at h
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨v,w,hv,hw,rfl⟩ := Nat.dvd_mul.mp hy
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 991)).mp hv with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 1783)).mp hw with rfl | rfl <;> decide

/-- The odd part of the binary component occupies a strict dyadic window. When
it draws on 65537 alone among the repeated primes, the first 2146 exponents
force an empty set of terminals and an exponent at most 34. -/
theorem fermat_alternatives {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n))
    (floor : ∀ z ∈ S, 2101*S.card+6299 ≤ 4*z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : padicValNat 2 n % 32 = 16) (hf : 65537^2 ∣ n) :
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let Q := P \ {3,5,7,19,31,223,991,1783}
  let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
  let Y := ((2^a+1)*(∏p ∈ A,(p+1))) / (∏p ∈ A,p)
  let i := Y.factorization 2
  let D := Y / 2^i
  (2^(a-i)<D ∧ 33554432*D<33572107*2^(a-i)) ∧ 65537∣D ∧ ((∃ t j : ℕ, t ∣ 33572107 ∧ D=t*65537^j ∧ ((t=1 ∧ j≤34) ∨ 2146<j)) ∨ (∃ z ∈ S, z≠65537 ∧ z∣D)) := by
  classical
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let Q := P \ {3,5,7,19,31,223,991,1783}
  let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
  let Y := ((2^a+1)*(∏p ∈ A,(p+1))) / (∏p ∈ A,p)
  let i := Y.factorization 2
  let D := Y / 2^i
  let K := ∏z ∈ S, z^n.factorization z
  let K' := ∏z ∈ S, (1+z^n.factorization z)
  have hfP : Nat.Prime 65537 := by norm_num
  have hfS := (hs 65537).mpr ⟨hfP,by decide,hf⟩
  have hc := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hfS⟩)
  have sp (z : ℕ) (hz : z ∈ S) := ((hs z).mp hz).1
  have big (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := by
    have ht := floor z hz
    clear * - hc ht
    omega
  have sf : ∀ r ∈ n.primeFactors, r≠2 → r ∉ S → n.factorization r=1 := by
    intro r hr hr2 hout
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2≤n.factorization r := fun he =>
      hout ((hs r).mpr ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    clear * - pos lt
    omega
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by clear * - hm; omega)
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 sf
  have equals : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext z
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro hz
      obtain ⟨pr,ne,sq⟩ := (hs z).mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
        ⟨pr,(dvd_pow_self z (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩⟩,hz⟩
  rw [equals,Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*K'*(∏p ∈ P,(p+1)) = 2^(a+1)*K*(∏p ∈ P,p) at bal
  have hKK : K<K' := Finset.prod_lt_prod_of_nonempty (fun z hz =>
    pow_pos (sp z hz).pos _) (fun z _ => by simpa only [Nat.add_comm 1] using Nat.lt_succ_self (z^n.factorization z)) ⟨_,hfS⟩
  have hP : ∀ p ∈ P, p.Prime ∧ p≠2 := by
    intro p hp
    have m := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase m),Finset.ne_of_mem_erase m⟩
  have mem (p : ℕ) (pr : p.Prime) (ne : p≠2) (lt : p<2100) (hd : p∣n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,
      fun h => (not_le_of_gt lt) (big _ h)⟩
  have hL : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P := by
    intro p h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem _ (by norm_num) (by decide) (by decide) <;> assumption
  obtain ⟨hd,odd,_,lo,hi,root⟩ := residual_window hP hKK hL bal
  change D ∣ 33572107*K at hd
  change 2^(a-i)<D at lo
  change 33554432*D<33572107*2^(a-i) at hi
  have froot : 65537 ∣ 2^a+1 := by
    have aa : a=16*(2*(a/32)+1) := by change a%32=16 at hm; clear * - hm; omega
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.odd_mult (c:=16) (m:=2*(a/32)+1) ⟨_,rfl⟩
    rw [←aa] at lift
    exact lift
  have noF : 65537 ∉ Q := fun h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2 hfS
  have fd : 65537 ∣ D := root 65537 hfP (by decide) noF froot
  refine ⟨⟨lo,hi⟩,fd,?_⟩
  by_cases other : ∃ z ∈ S, z≠65537 ∧ z∣D
  · exact Or.inr other
  left
  obtain ⟨t,w,ht,hw,eq⟩ := Nat.dvd_mul.mp hd
  have kd : 0 < K := Finset.prod_pos fun z hz => pow_pos (sp z hz).pos _
  have wp : w ≠ 0 := by rintro rfl; exact kd.ne' (Nat.zero_dvd.mp hw)
  have poww := Nat.eq_prime_pow_of_unique_prime_dvd (p:=65537) wp (by
    intro q pr qw
    obtain ⟨z,hz,qz⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp (qw.trans hw)
    have qeq := (Nat.prime_dvd_prime_iff_eq pr (sp z hz)).mp (pr.dvd_of_dvd_pow qz)
    subst z
    by_contra ne
    exact other ⟨q,hz,ne,(qw.mul_left t).trans (dvd_of_eq eq)⟩)
  let j := w.primeFactorsList.length
  have dform : D=t*65537^j := eq.symm.trans (congrArg (t*·) poww)
  refine ⟨t,j,ht,dform,?_⟩
  by_cases bound : j≤2146
  · exact Or.inl (pure_fermat_gap (terminal_divisors ht) bound (dform ▸ lo) (dform ▸ hi))
  · exact Or.inr (Nat.lt_of_not_ge bound)

/-- Bound the binary exponent when 65537 supplies the entire repeated-prime contribution. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
    3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    31∣n → (∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223∣n → 991∣n → 1783∣n → 48≤padicValNat 2 n →
    2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card≤20 →
    (∀ z ∈ S, 2101*S.card+6299 ≤ 4*z) →
    padicValNat 2 n%32=16 → 65537^2∣n →
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let Q := P \ {3,5,7,19,31,223,991,1783}
  let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
  let Y := ((2^a+1)*(∏p ∈ A,(p+1))) / (∏p ∈ A,p)
  let i := Y.factorization 2
  let D := Y / 2^i
  (2^(a-i)<D ∧ 33554432*D<33572107*2^(a-i)) → 65537∣D → (∃ t j : ℕ, t ∣ 33572107 ∧ D=t*65537^j ∧ ((t=1 ∧ j≤34) ∨ 2146<j)) → a≤B

/-- Bound the binary exponent when two distinct repeated primes divide the residual. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
    3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    31∣n → (∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223∣n → 991∣n → 1783∣n → 48≤padicValNat 2 n →
    2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card≤20 →
    (∀ z ∈ S, 2101*S.card+6299 ≤ 4*z) →
    padicValNat 2 n%32=16 → 65537^2∣n →
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let Q := P \ {3,5,7,19,31,223,991,1783}
  let A := Q.filter fun s => ∃ r ∈ Q, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y => y ∈ Q ∧ y ∣ x+1) r s
  let Y := ((2^a+1)*(∏p ∈ A,(p+1))) / (∏p ∈ A,p)
  let i := Y.factorization 2
  let D := Y / 2^i
  (2^(a-i)<D ∧ 33554432*D<33572107*2^(a-i)) → 65537∣D → (∃ z ∈ S, z≠65537 ∧ z∣D) → a≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩ r _
  refine ⟨max B C, ?_⟩
  intro n hn _ S hs hadm1 hadm2 _ h3 h5 h7 h19 hall _ _ h31 small h223 h991 h1783 h48 thick card _ _ _ _ floor hm hf
  obtain ⟨win,fd,pure|mixed⟩ := fermat_alternatives hn hs floor h3 h5 h7 h19 h31 h223 h991 h1783 hm hf
  · exact (hB n hn S hs hadm1 hadm2 h3 h5 h7 h19 hall h31 small h223 h991 h1783 h48 thick card floor hm hf win fd pure).trans (le_max_left _ _)
  · exact (hC n hn S hs hadm1 hadm2 h3 h5 h7 h19 hall h31 small h223 h991 h1783 h48 thick card floor hm hf win fd mixed).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R3
