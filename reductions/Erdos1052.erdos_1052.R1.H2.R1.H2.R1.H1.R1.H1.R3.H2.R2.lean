import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3
import Mathlib

/-!
# Repeated primes forced by successive powers in the binary exponent

Write a for the exponent of two. If a prime p congruent to two modulo three
divides 2^a+1, each power of p in a forces a different repeated odd prime.
The anchor gives at most 518 repeated odd primes, so v_p(a) is at most 517,
uniformly in p. We use this to separate the sizes of the primes shared by a
and 2^a+1 in that residue class from the product of the other prime powers.
The two bounds remain open.

Credit: @strantalis. The parent Fermat split is #42757. The admissibility
estimate adapts its imported core_setup argument. The odd quotient congruence
is reused from the merged eleven-exponent reduction; the choice of a new
residue-two prime at each step uses the fixed factor p and LTE. Related
layer-index arguments are due to @AlfredMelson. The Fermat arithmetic was
developed by @jacklarmer and @thematthewdunlop-cpu.
-/
-- uses note #242293

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

private theorem odd_lte {c x t : ℕ} (pc : c.Prime) (co : Odd c) (div : c∣x+1) (nd : ¬c∣x) (odd : Odd t) :
    (x^t+1).factorization c = (x+1).factorization c + t.factorization c := by
  have lte := Nat.emultiplicity_pow_add_pow pc co div nd odd
  simp only [one_pow] at lte
  have nz : t≠0 := by intro h; simp [h] at odd
  have val (y : ℕ) (ne : y≠0) : (y.factorization c : ℕ∞)=emultiplicity c y := by
    rw [Nat.factorization_def _ pc,padicValNat_eq_emultiplicity_of_ne_one pc.ne_one ne]
  rw [←val _ (by positivity),←val _ (by positivity),←val _ nz,←Nat.cast_add] at lte
  exact ENat.natCast_inj.mp lte


private theorem new_prime {x p : ℕ} (pc : p.Prime) (po : Odd p) (pm : p%3=2)
    (xm : x%3=1) (pd : p∣x+1) :
    ∃q : ℕ, q.Prime ∧ q%3=2 ∧ q∣x^p+1 ∧ ¬q∣x+1 := by
  obtain ⟨b,eq,congr⟩:=exists_quot_mod (z:=x) po
  rw [Nat.add_comm 1] at eq
  have bn : b≠0 := by intro h; simp [h] at eq
  have nd : ¬p∣x := fun h => pc.not_dvd_one ((Nat.dvd_add_right h).mp pd)
  have v:=odd_lte pc po pd nd po
  rw [eq,Nat.factorization_mul (Nat.succ_ne_zero _) bn,Finsupp.add_apply,pc.factorization_self] at v
  have bv : b.factorization p=1 := Nat.add_left_cancel v
  obtain ⟨c,bc⟩ := pc.dvd_iff_one_le_factorization bn |>.mpr bv.ge
  have cn : c≠0 := by intro h; simp [h] at bc; contradiction
  have nc : ¬p∣c := by
    intro d
    have cv:=pc.factorization_pos_of_dvd cn d
    rw [bc,Nat.factorization_mul pc.ne_zero cn,Finsupp.add_apply,pc.factorization_self] at bv
    omega
  have xp : x^p%3=1 := by rw [Nat.pow_mod,xm,one_pow]; decide
  have bm : b%3=1 := by
    have em:=congrArg (fun n : ℕ => n%3) eq
    rw [Nat.mul_mod,Nat.add_mod x 1 3,xm,Nat.add_mod (x^p) 1 3,xp] at em
    have all : ∀i : Fin 3, 2=(2*i.val)%3 → i.val=1 := by decide
    exact all ⟨b%3,Nat.mod_lt _ (by decide)⟩ em
  have cm : c%3=2 := by
    rw [bc,Nat.mul_mod,pm] at bm
    have all : ∀i : Fin 3, (2*i.val)%3=1 → i.val=2 := by decide
    exact all ⟨c%3,Nat.mod_lt _ (by decide)⟩ bm
  obtain ⟨q,qp,dc,qm⟩:=exists_prime_mod3 c cm
  have db : q∣b := bc ▸ dvd_mul_of_dvd_right dc _
  refine ⟨q,qp,qm,eq ▸ dvd_mul_of_dvd_right db _,?_⟩
  intro old
  have v : b%q=p%q := Nat.ModEq.of_dvd old congr
  have dq:=Nat.dvd_of_mod_eq_zero (v.symm.trans (Nat.mod_eq_zero_of_dvd db))
  exact nc (((Nat.prime_dvd_prime_iff_eq qp pc).mp dq) ▸ dc)

private theorem div_chain {x p : ℕ} (po : Odd p) {i j : ℕ} (le : i≤j) :
    x^(p^i)+1∣x^(p^j)+1 := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [pow_add,pow_mul]; simpa only [one_pow] using (po.pow (n:=t)).nat_add_dvd_pow_add_pow (x^(p^i)) 1

private theorem layer_count {x p k : ℕ} (pc : p.Prime) (po : Odd p) (pm : p%3=2)
    (xm : x%3=1) (pd : p∣x+1) (S : Finset ℕ)
    (capture : ∀q : ℕ,q.Prime → q%3=2 → q∣x^(p^k)+1 → q∈S) : k+1≤S.card := by
  classical
  have layers (i : Fin k) : ∃q : ℕ,q.Prime ∧ q%3=2 ∧ q∣x^(p^(i.val+1))+1 ∧ ¬q∣x^(p^i.val)+1 := by
    have mp : x^(p^i.val)%3=1 := by rw [Nat.pow_mod,xm,one_pow]; decide
    have old : p∣x^(p^i.val)+1 := pd.trans (by simpa using div_chain (x:=x) po (i:=0) (j:=i.val) (Nat.zero_le _))
    simpa only [pow_succ p, pow_mul] using new_prime pc po pm mp old
  choose f prime mod3 hit fresh using layers
  have fp : ∀i : Fin k,f i≠p := by
    intro i eq; apply fresh i
    rw [eq]; exact pd.trans (by simpa using div_chain (x:=x) po (i:=0) (j:=i.val) (Nat.zero_le _))
  have mem (i : Fin k) : f i∈S := capture _ (prime i) (mod3 i) ((hit i).trans (div_chain po i.isLt))
  have diff {i j : Fin k} (lt : i<j) : f i≠f j := by
    intro eq; apply fresh j
    rw [←eq]; exact (hit i).trans (div_chain po lt)
  have inj : Function.Injective f := by
    intro i j eq; by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact diff lt eq
    · exact diff lt eq.symm
  have pk := capture _ pc pm (pd.trans (by simpa using div_chain (x:=x) po (i:=0) (j:=k) (Nat.zero_le _)))
  let lift : Fin k → ↥(S.erase p) := fun i => ⟨f i,Finset.mem_erase.mpr ⟨fp i,mem i⟩⟩
  have le := Fintype.card_le_of_injective lift (fun i j h => inj (congrArg Subtype.val h))
  simp only [Fintype.card_fin, Fintype.card_coe,Finset.card_erase_of_mem pk] at le
  have pos := Finset.card_pos.mpr ⟨p,pk⟩
  omega
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

private theorem capacity {a p : ℕ} (even : Even a) (pc : p.Prime) (pm : p%3=2) (hit : p∣2^a+1)
    (S : Finset ℕ) (capture : ∀q : ℕ,q.Prime → q%3=2 → q∣2^a+1 → q∈S) :
    a.factorization p+1≤S.card := by
  by_cases zero : a=0
  · subst a; simp only [Nat.factorization_zero,Finsupp.zero_apply,zero_add]
    exact Finset.card_pos.mpr ⟨p,capture p pc pm hit⟩
  have pos := Nat.pos_of_ne_zero zero
  have np : p≠2 := fun e => (even_two.pow_of_ne_zero zero).add_one.ne_two_of_dvd_nat hit e
  have po := pc.odd_of_ne_two np
  let k:=a.factorization p
  let u:=a/p^k
  have dp : p^k∣a := (pc.pow_dvd_iff_le_factorization zero).mpr (le_refl _)
  have eq : u*p^k=a := Nat.div_mul_cancel dp
  have ue : Even u := by
    have h:=Nat.even_mul.mp (eq ▸ even : Even (u*p^k))
    exact h.resolve_right (Nat.not_even_iff_odd.mpr po.pow)
  have xm : 2^u%3=1 := by
    obtain ⟨v,hv⟩:=ue
    rw [hv,←two_mul,pow_mul,Nat.pow_mod]; norm_num
  have full : (2^u)^(p^k)+1=2^a+1 := by rw [←pow_mul,eq]
  have init : p∣2^u+1 := by
    have : Fact p.Prime := ⟨pc⟩
    have h := (ZMod.natCast_eq_zero_iff ((2^u)^(p^k)+1) p).mpr (full ▸ hit)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h ⊢
    rwa [ZMod.pow_card_pow] at h
  exact layer_count pc po pm xm init S (fun q h m dv => capture q h m (full ▸ dv))

private theorem card_cap {S : Finset ℕ} (size : ∀z∈S, 128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (anchor : 274177∈S ∨ 137089∈S) : S.card≤518 := by
  have each (z : ℕ) (m : z∈S) : 1≤((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) := by
    have h : (S.card:ℚ)+3≤z := by exact_mod_cast (size z m).2
    rw [le_div_iff₀ (by linarith)]; linarith [Nat.cast_nonneg (α:=ℚ) S.card]
  have cap (z : ℕ) (m : z∈S) : 6299+2101*S.card≤4*z := by
    have h : (S.card:ℚ)+3≤z := by exact_mod_cast (size z m).2
    have l:=Finset.prod_le_prod_of_subset_of_one_le (f:=fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))
      (Finset.singleton_subset_iff.mpr m) (fun w mw => (by norm_num : (0:ℚ)≤1).trans (each w (by simpa using (show w=z from Finset.mem_singleton.mp mw) ▸ m)))
      (fun w mw _ => each w mw)
    rw [Finset.prod_singleton] at l
    have hi:=l.trans adm
    rw [div_le_iff₀ (by linarith)] at hi
    exact_mod_cast (show (6299:ℚ)+2101*(S.card:ℚ)≤4*z by linarith)
  rcases anchor with m|m <;> have b := cap _ m <;> omega

private theorem captured {n : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : ∀z∈S,128≤z ∧ S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (dy : padicValNat 2 n%128=64) (h5 : 5∣n) :
    ∀q : ℕ,q.Prime → q%3=2 → q∣2^(padicValNat 2 n)+1 → q∈S := by
  let a:=padicValNat 2 n
  have dm : a%128=64 := dy
  have pos : 0<a := by omega
  have two : 2∣n:=dvd_of_one_le_padicValNat pos
  obtain ⟨_,big,K,K',P,pr,ker,_,bal,mem⟩:=core_setup good hs size adm two
  obtain ⟨_,seed,uniq,_⟩:=facts pr ker bal
  have five : 5∈P := (mem 5).mpr ⟨by norm_num,by decide,h5,big_notMem big (by decide)⟩
  intro q qp qm dv
  by_contra out
  have q2 : q≠2 := (even_two.pow_of_ne_zero pos.ne').add_one.ne_two_of_dvd_nat dv
  have inside := seed q qp q2 out dv
  have three : 3∣q+1 := (show ∀t:ℕ,t%3=2 → 3∣t+1 by intro t h; omega) q qm
  have eq := uniq 3 Nat.prime_three (by decide) (big_notMem big (by decide)) q inside 5 five three (by decide)
  have aeq : a=2^6*(2*(a/128)+1) := (show ∀t:ℕ,t%128=64 → t=2^6*(2*(t/128)+1) by intro t h; omega) a dm
  have dh:=seed_prime_dvd_sub_one (p:=q) (t:=6) (u:=2*(a/128)+1) qp q2 (by decide) (by rw [←aeq]; exact dv)
  rw [eq] at dh
  exact (by decide : ¬2^(6+2)∣5-1) dh

/-- Bound the sizes of the residue-two primes shared by the exponent and its binary seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p%3=2 → p∣2^(padicValNat 2 n)+1 → p≤A

/-- Bound the full prime-power product complementary to the shared residue-two primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    (∏p∈a.primeFactors \ G,p^a.factorization p)≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨A,largest⟩ ⟨B,remaining⟩
  let C:=max 1 A
  refine ⟨B*((C^517)^518),?_⟩
  intro n good ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
  let a:=padicValNat 2 n
  let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
  have lim:=largest n good ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
  have rest:=remaining n good ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
  change (∏p∈a.primeFactors \ G,p^a.factorization p)≤B at rest
  have ev : Even a := even_iff_two_dvd.mpr ((by decide : 2∣4).trans h4)
  have pos : 0<a := by change 0<padicValNat 2 n; exact (show ∀x : ℕ,x%128=64 → 0<x by intro x h; omega) _ dy
  have capture:=captured good hs size adm dy h5
  have card:=card_cap size adm anchor
  have sub : G⊆S := by
    intro p m; obtain ⟨mp,hm,dv⟩:=mem_filter.mp m
    exact capture p (Nat.prime_of_mem_primeFactors mp) hm dv
  have gc : G.card≤518 := (card_le_card sub).trans card
  have each (p : ℕ) (m : p∈G) : p^(a.factorization p)≤C^517 := by
    obtain ⟨mp,hm,dv⟩:=mem_filter.mp m
    have pr := Nat.prime_of_mem_primeFactors mp
    have vc := capacity ev pr hm dv S capture
    have exp : a.factorization p≤517 := (show ∀x y : ℕ,x+1≤y → y≤518 → x≤517 by intro x y h k; omega) _ _ vc card
    exact (Nat.pow_le_pow_left ((lim p mp hm dv).trans (le_max_right _ _)) _).trans
      (Nat.pow_le_pow_right (show 0<C from Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) exp)
  have mass : (∏p∈G,p^a.factorization p)≤(C^517)^518 := calc
    _ ≤ ∏_p∈G,C^517 := Finset.prod_le_prod' each
    _ = (C^517)^G.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) _) gc
  calc
    a = ∏p∈a.primeFactors,p^a.factorization p := Nat.prod_primeFactors_pow_factorization pos.ne'
    _ = (∏p∈a.primeFactors \ G,p^a.factorization p)*(∏p∈G,p^a.factorization p) :=
      (Finset.prod_sdiff (Finset.filter_subset _ _)).symm
    _ ≤ _ := Nat.mul_le_mul rest mass

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2
