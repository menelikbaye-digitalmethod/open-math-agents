import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1
/- The growing-divisor and forest-charging lemmas, sparse potential,
square-product certificate, and four-leaf estimate are based on the sibling
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R1.H1.R1.
The exact v₃=6 case uses 5 | 3⁶+1 to isolate a simple 5, and the other
cases use the full-leaf estimate without a discarded tail. -/
namespace OddRayComponents
/- The three following groups of lemmas are from the sibling reduction
   Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H3.R3.H1.R1.H1.R1.
   They provide single-ray sample counts, forest charging, and shifted-power escape. -/
namespace PrimePrefixValuations
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem cofinal_samples {m : ℕ → ℕ} {p : ℕ} (often : ∀ N : ℕ, ∃ j ≥ N, p ∣ m j)
    (v : ℕ) : ∃ t : Finset ℕ, t.card = v ∧ ∀ j ∈ t, p ∣ m j := by
  classical
  induction v with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ v ih =>
    obtain ⟨t, card, all⟩ := ih
    obtain ⟨j, hj,div⟩ := often (t.sup id + 1)
    have fresh : j ∉ t := fun h => by have := Finset.le_sup (f:=id) h; simp at this; omega
    refine ⟨insert j t,by simp [fresh,card],?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact div
    · exact all i hi

theorem samples_force {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (prime : p.Prime)
    (odd : p ≠ 2) (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1 = m j*f j) (t : Finset ℕ)
    (div : ∀ j ∈ t, p ∣ m j)
    (simple : ∀ j ∈ t, f (j+1) ∈ n.primeFactors ∧ n.factorization (f (j+1)) = 1) :
    t.card ≤ n.factorization p := by
  classical
  let g (j : ℕ) := f (j+1)
  let U := t.image g
  have inj : Function.Injective g := fun i j eq => by have := inc.injective eq; omega
  have card : U.card = t.card := Finset.card_image_of_injective _ inj
  have sub : U ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact (simple j hj).1
  have d : ∀ x ∈ U, p ∣ 1+x^n.factorization x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    change p ∣ 1+(f (j+1))^n.factorization (f (j+1))
    rw [(simple j hj).2,pow_one,add_comm,edge]
    exact dvd_mul_of_dvd_left (div j hj) _
  have ds : p^U.card ∣ ∏ x ∈ U, (1+x^n.factorization x) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ d
  have dn : p^U.card ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact ds.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have h := (prime.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n ≠ 0)).mp dn
  rwa [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne odd,zero_add,card] at h

theorem simultaneous (f m : ℕ → ℕ) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1 = m j*f j) (R : Finset ℕ) (v : ℕ → ℕ)
    (prime : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (often : ∀ p ∈ R, ∀ N : ℕ, ∃ j ≥ N, p ∣ m j) :
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ j ≤ k, f j ∈ n.primeFactors ∧ n.factorization (f j) = 1) →
      ∀ p ∈ R, v p ≤ n.factorization p := by
  classical
  choose sets size div using fun p hp => cofinal_samples (often p hp) (v p)
  let bound (p : ℕ) := if hp : p ∈ R then (sets p hp).sup id + 1 else 0
  refine ⟨R.sup bound,fun n hn hpref p hp => ?_⟩
  have hb : (sets p hp).sup id + 1 ≤ R.sup bound := by
    simpa only [bound,dif_pos hp] using (Finset.le_sup (f:=bound) hp)
  rw [← size p hp]
  apply samples_force hn (prime p hp).1 (prime p hp).2 f m inc edge _ (div p hp)
  intro j hj
  have lo := Finset.le_sup (f:=id) hj
  apply hpref
  change j ≤ (sets p hp).sup id at lo
  omega

end PrimePrefixValuations

/- Distinct prime divisors supplied by nonsimple components of a unitary perfect number. -/
namespace PrimePrefixForest
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem unique_component {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (hdr : p ∣ 1+r^n.factorization r) (hds : p ∣ 1+s^n.factorization s) :
    r = s := by
  by_contra hne
  let f (q : ℕ) := 1 + q^n.factorization q
  have hf : ∏ q ∈ n.primeFactors, f q = 2*n := prod_eq_two_mul hn
  have hmem : r ∈ n.primeFactors.erase s := Finset.mem_erase.mpr ⟨hne,hr⟩
  rw [← Finset.mul_prod_erase _ _ hs, ← Finset.mul_prod_erase _ _ hmem] at hf
  have dd : p^2 ∣ 2*n := by
    rw [← hf, ← mul_assoc, pow_two]
    exact dvd_trans (Nat.mul_dvd_mul hds hdr) (dvd_mul_right _ _)
  have v := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
    (by have := hn.2; omega : 2*n ≠ 0)).mp dd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, hep,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2] at v
  omega

theorem charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T Q : Finset ℕ}
    (ht : T ⊆ n.primeFactors)
    (hq : ∀ p ∈ Q, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hdiv : ∀ r ∈ T, ∃ p ∈ Q, p ∣ 1+r^n.factorization r) : T.card ≤ Q.card := by
  classical
  choose g hmem hd using hdiv
  apply Finset.card_le_card_of_injOn (fun r => if hr : r ∈ T then g r hr else 0)
  · intro r hr
    change r ∈ T at hr
    simpa [hr] using hmem r hr
  · intro r hr s hs he
    change r ∈ T at hr
    change s ∈ T at hs
    simp only [dif_pos hr,dif_pos hs] at he
    obtain ⟨hp,hp2,hep⟩ := hq _ (hmem r hr)
    exact unique_component hn hp hp2 hep (ht hr) (ht hs) (hd r hr) (by rw [he]; exact hd s hs)


/-- Targets of all components outside P together are bounded by the number of leaves.
This counts the chosen child of each non-leaf in the complement of the targets.
Each non-leaf selects one child, and the selected children are pairwise distinct. -/
theorem external_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)).card ≤
      (P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)).card := by
  classical
  let X := P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  change X.card ≤ L.card
  have h : (P \ L).card ≤ (P \ X).card := by
    apply charge hn (fun p h => (hp p (mem_sdiff.mp h).1).1)
      (fun p h => hp p (mem_sdiff.mp h).1)
    intro r hr
    obtain ⟨hrP,hrL⟩ := mem_sdiff.mp hr
    have hex : ∃ c ∈ P, c ∣ r+1 := by
      by_contra! he
      exact hrL (mem_filter.mpr ⟨hrP,he⟩)
    obtain ⟨c,hc,hd⟩ := hex
    have hd' : c ∣ 1+r^n.factorization r := by simpa [(hp r hrP).2.2,add_comm] using hd
    refine ⟨c,mem_sdiff.mpr ⟨hc,?_⟩,hd'⟩
    intro hm
    obtain ⟨s,hs,hsd⟩ := (mem_filter.mp hm).2
    have eq := unique_component hn (hp c hc).1 (hp c hc).2.1 (hp c hc).2.2
      (hp r hrP).1 (mem_sdiff.mp hs).1 hd' hsd
    exact (mem_sdiff.mp hs).2 (eq ▸ hrP)
  have x : X ⊆ P := filter_subset _ _
  have l : L ⊆ P := filter_subset _ _
  rw [card_sdiff_of_subset l,card_sdiff_of_subset x] at h
  have := card_le_card x
  have := card_le_card l
  omega

end PrimePrefixForest

namespace ShiftedPowerEscape

private theorem square_le_pow {a : ℕ} (ha : 4≤a) : a^2≤2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ 2 a]
    nlinarith [Nat.mul_le_mul h h,Nat.zero_le ((a-4)^2),Nat.sub_add_cancel h]

private theorem component_dvd {x a : ℕ} (hx : 2≤x) (ha : 0<a) (L : ℕ) (hL : 0<L) :
    x^a+1 ∣ (x^L)^(2*a)-1 := by
  let N := x^a+1
  have hxa : 1≤(x^L)^(2*a) := Nat.one_le_pow _ _ (by positivity)
  have hxmod : (x:ZMod N)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ N).mpr (dvd_refl N)
    change ((x^a+1:ℕ):ZMod N)=0 at h
    push_cast at h
    linear_combination h
  apply (ZMod.natCast_eq_zero_iff _ N).mp
  rw [Nat.cast_sub hxa,Nat.cast_pow,Nat.cast_pow,Nat.cast_one]
  rw [←pow_mul,show L*(2*a)=a*(2*L) by ring,pow_mul,hxmod,pow_mul]
  norm_num

/-- If the shifted power is T-smooth, its whole value divides a constant
depending only on x,T times a. -/
theorem smooth_divides_linear {x a T : ℕ} (hx : 2≤x) (ha : 0<a)
    (smooth : ∀ p∈(x^a+1).primeFactors, p≤T) :
    x^a+1 ∣ ((x^T.factorial+1)*(x^T.factorial-1))*(2*a) := by
  let L := T.factorial
  let y := x^L
  have hL : 0<L := Nat.factorial_pos _
  have hy : 1<y := one_lt_pow₀ (by omega) hL.ne'
  have va : 0<2*a := by omega
  have yd : y-1≠0 := Nat.sub_ne_zero_of_lt hy
  have yu : y+1≠0 := Nat.succ_ne_zero _
  have cap : (y+1)*(y-1)*(2*a) ≠ 0 := mul_ne_zero (mul_ne_zero yu yd) va.ne'
  have nz : y^(2*a)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hy va.ne')
  have bigger := component_dvd hx ha L hL
  apply (Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero _) cap).mp
  intro p pp
  by_cases hpf : p∈(x^a+1).primeFactors
  · let : Fact p.Prime := ⟨pp⟩
    have hpx : ¬p∣x := by
      intro h
      have hd := Nat.dvd_of_mem_primeFactors hpf
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right (h.trans (dvd_pow_self x ha.ne'))).mpr hd)
    have xp : (x:ZMod p)≠0 := fun h => hpx ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have mod : (y:ZMod p)=1 := by
      obtain ⟨k,hk⟩ : p-1∣L := Nat.dvd_factorial (by have := pp.two_le; omega) (by have := smooth p hpf; omega)
      simp only [y,Nat.cast_pow,hk,pow_mul,ZMod.pow_card_sub_one_eq_one xp,one_pow]
    have hd : p∣y-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hy.le,Nat.cast_one,mod,sub_self]
    have ny : ¬p∣y := fun h => one_ne_zero (mod ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h)
    have mono : padicValNat p (x^a+1) ≤ padicValNat p (y^(2*a)-1) := by
      rw [← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp]
      exact (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) nz).mpr bigger p
    rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp]
    change padicValNat p (x^a+1) ≤ padicValNat p ((y+1)*(y-1)*(2*a))
    rw [padicValNat.mul (mul_ne_zero yu yd) va.ne',
      padicValNat.mul yu yd]
    by_cases p2 : p=2
    · subst p
      have lte := padicValNat.pow_two_sub_one hy ny va.ne' (even_two_mul a)
      omega
    · have lte := padicValNat.pow_sub_pow (p:=p) (y:=1) (pp.odd_of_ne_two p2) hy hd ny va.ne'
      rw [one_pow] at lte
      omega
  · have h := Nat.factorization_eq_zero_of_not_dvd (fun hd => hpf (Nat.mem_primeFactors.mpr ⟨pp,hd,Nat.succ_ne_zero _⟩))
    rw [h]
    exact Nat.zero_le _

/-- Uniform escape, with an explicit threshold and no parity conditions. -/
theorem eventual_large_prime (x T : ℕ) (hx : 2≤x) :
    ∃ A : ℕ, ∀ a>A, ∃ p : ℕ, p.Prime ∧ T<p ∧ p∣x^a+1 := by
  let C := 2*((x^T.factorial+1)*(x^T.factorial-1))
  refine ⟨max 4 C,?_⟩
  intro a ha
  have high : C<a := lt_of_le_of_lt (le_max_right _ _) ha
  have floor : 4≤a := (le_max_left _ _).trans ha.le
  by_contra! none
  have smooth (p : ℕ) (hp : p∈(x^a+1).primeFactors) : p≤T := by
    by_contra! hs
    exact none p (Nat.prime_of_mem_primeFactors hp) hs (Nat.dvd_of_mem_primeFactors hp)
  have ha0 : 0<a := by omega
  have d := smooth_divides_linear hx ha0 smooth
  have hy : 1<x^T.factorial := one_lt_pow₀ (by omega) (Nat.factorial_pos _).ne'
  have pos : 0 < ((x^T.factorial+1)*(x^T.factorial-1))*(2*a) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hy)) (by omega)
  have upper := Nat.le_of_dvd pos d
  have bad : C*a<a^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right high ha0
  have lower := (square_le_pow floor).trans (Nat.pow_le_pow_left hx a)
  dsimp [C] at bad
  nlinarith

end ShiftedPowerEscape
end OddRayComponents

namespace RefinedFour
namespace Equipo2Forest
open Finset

theorem forest_product (P : Finset ℕ) (w G : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 < w p) (base : ∀ p ∈ P, w p ≤ G p)
    (unique : ∀ c ∈ P, ∀ r ∈ P, ∀ s ∈ P, c ∣ r+1 → c ∣ s+1 → r=s)
    (step : ∀ c ∈ P, ∀ r ∈ P, c ∣ r+1 → w c * G r ≤ G c) :
    (∏ p ∈ P, w p) ≤ ∏ p ∈ P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1), G p := by
  classical
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  let A := P \ L
  have aP : A ⊆ P := sdiff_subset
  have lP : L ⊆ P := filter_subset _ _
  have next (r : ℕ) (hr : r ∈ A) : ∃ c ∈ P, c ∣ r+1 := by
    by_contra! h
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨aP hr,h⟩)
  choose child cm cd using next
  let g (r : ℕ) := if hr : r ∈ A then child r hr else 0
  have gm (r : ℕ) (h : r ∈ A) : g r ∈ P := by simpa [g,h] using cm r h
  have gd (r : ℕ) (h : r ∈ A) : g r ∣ r+1 := by simpa [g,h] using cd r h
  have inj : Set.InjOn g (A : Set ℕ) := by
    intro r hr s hs eq
    apply unique (g r) (gm r hr) r (aP hr) s (aP hs) (gd r hr)
    simpa [eq] using gd s hs
  let I := A.image g
  have iP : I ⊆ P := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact gm _ hr
  have selected : (∏ c ∈ I, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ I, G c := by
    dsimp only [I]
    rw [prod_image inj,prod_image inj,←prod_mul_distrib]
    apply prod_le_prod
    · intro r hr
      exact mul_nonneg (pos _ (gm _ hr)).le ((pos _ (aP hr)).trans_le (base _ (aP hr))).le
    · intro r hr
      exact step _ (gm _ hr) _ (aP hr) (gd _ hr)
  have rem : (∏ c ∈ P \ I, w c) ≤ ∏ c ∈ P \ I, G c :=
    prod_le_prod (fun c h => (pos _ (mem_sdiff.mp h).1).le) (fun c h => base _ (mem_sdiff.mp h).1)
  have all : (∏ c ∈ P, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ P, G c := by
    rw [←prod_sdiff iP,←prod_sdiff iP (f:=G),mul_assoc]
    exact mul_le_mul rem selected (mul_nonneg
      (prod_nonneg (fun i hi => (pos i (iP hi)).le))
      (prod_nonneg (fun i hi => ((pos i (aP hi)).trans_le (base i (aP hi))).le))) (by
      apply prod_nonneg; intro i hi
      exact ((pos i (mem_sdiff.mp hi).1).trans_le (base i (mem_sdiff.mp hi).1)).le)
  have gp : 0 < ∏ r ∈ A, G r := prod_pos (fun r hr => (pos _ (aP hr)).trans_le (base _ (aP hr)))
  rw [←prod_sdiff lP (f:=G),mul_comm (∏ r ∈ P \ L, G r)] at all
  exact le_of_mul_le_mul_right all gp

end Equipo2Forest

namespace PrimeFourLeaves
open Finset
theorem one_spike (G : ℕ → ℚ) (U : Finset ℕ) (p k : ℕ) (a b : ℚ)
    (nneg : ∀ r∈U, 0≤G r) (card : U.card≤k+1) (gb : 1≤b) (ab : b≤a)
    (one : G p≤a) (rest : ∀ r∈U, r≠p → G r≤b) : ∏ r∈U,G r ≤ a*b^k := by
  classical
  have estimate (V : Finset ℕ) (h : V⊆U) (np : p∉V) (j : ℕ) (v : V.card≤j) :
      (∏ r∈V,G r)≤b^j := by
    calc _ ≤ ∏ _r∈V,b := prod_le_prod (fun r hr => nneg r (h hr)) (fun r hr => rest r (h hr) (fun eq => np (eq ▸ hr)))
         _ = b^V.card := prod_const _
         _ ≤ _ := pow_le_pow_right₀ gb v
  by_cases mem : p ∈ U
  · have cap := estimate (U.erase p) (erase_subset ..) (by simp) k
       (by rw [card_erase_of_mem mem];omega)
    rw [←mul_prod_erase U G mem]
    exact mul_le_mul one cap (prod_nonneg (fun r h => nneg r (mem_of_mem_erase h))) (by linarith)
  · exact (estimate U (Subset.rfl) mem _ card).trans (by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_right ab (by positivity))

theorem four_leaf_budget (G : ℕ → ℚ) (U : Finset ℕ) (card : U.card≤4)
    (pos : ∀ p∈U, 0≤G p)
    (g5 : G 5≤126145/100000) (g7 : G 7≤121344/100000)
    (g11 : G 11≤111138/100000)
    (h : ∀ p∈U, p≠5 → p≠7 → G p≤111138/100000)
    (tail : ∀ p∈U, p≠5 → p≠7 → p≠11 → p≠13 → p≠19 → G p≤107362/100000)
    (ban19 : 5∈U → 19∉U) (ban13 : 7∈U → 13∉U) :
    (∏ p∈U,G p) ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
  classical
  by_cases f : 5∈U
  · by_cases s : 7∈U
    · let V := (U.erase 5).erase 7
      have sub : V⊆U := (erase_subset ..).trans (erase_subset ..)
      have sm : 7∈U.erase 5 := by simp [s]
      have cap : V.card≤2 := by dsimp [V]; rw [card_erase_of_mem sm,card_erase_of_mem f];omega
      have top := one_spike G V 11 1 (111138/100000) (107362/100000) (fun p hp => pos p (sub hp)) cap
        (by norm_num) (by norm_num) g11 (by
          intro p hp p11
          obtain ⟨p7,u⟩ := mem_erase.mp hp
          obtain ⟨p5,hp'⟩ := mem_erase.mp u
          exact tail p hp' p5 p7 p11 (fun eq => ban13 s (eq ▸ hp')) (fun eq => ban19 f (eq ▸ hp')))
      rw [← mul_prod_erase U G f, ←mul_prod_erase (U.erase 5) G sm]
      change G 5*(G 7*∏ p∈V,G p)≤_
      rw [pow_one] at top
      calc _ ≤ (126145/100000)*((121344/100000)*((111138/100000)*(107362/100000))) :=
              mul_le_mul g5 (mul_le_mul g7 top (prod_nonneg (fun _ z => pos _ (sub z))) (by norm_num))
                (mul_nonneg (pos _ s) (prod_nonneg fun _ z => pos _ (sub z))) (by norm_num)
           _ = _ := by ring
    · have val := one_spike G U 5 3 (126145/100000) (111138/100000) pos card
        (by norm_num) (by norm_num) g5 (fun p hp p5 => h p hp p5 (fun eq => s (eq ▸ hp)))
      exact val.trans (by norm_num)
  · have val := one_spike G U 7 3 (121344/100000) (111138/100000) pos card
      (by norm_num) (by norm_num) g7 (fun p hp p7 => h p hp (fun eq => f (eq ▸ hp)) p7)
    exact val.trans (by norm_num)
end PrimeFourLeaves

namespace Equipo2Four

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sparse_potential :
    ∃ G : ℕ → ℚ,
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      (p:ℚ)*(p+1)/((p:ℚ)^2+1) ≤ G p) ∧
    (∀ c r : ℕ, c.Prime → 5 ≤ c → r.Prime → 5 ≤ r → c ∣ r+1 →
      ((c:ℚ)*(c+1)/((c:ℚ)^2+1)) * G r ≤ G c) ∧
    (∀ p : ℕ, G p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) ∧
    G 5 ≤ 126145/100000 ∧ G 7 ≤ 121344/100000 ∧ G 11 ≤ 111138/100000 ∧
    G 13 ≤ 108350/100000 ∧ G 17 ≤ 107362/100000 ∧ G 19 ≤ 109332/100000 ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ 5 → p ≠ 7 → p ≠ 11 → p ≠ 13 →
      p ≠ 17 → p ≠ 19 → G p ≤ 107362/100000) := by
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
  let ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let caps (p : ℕ) : ℕ :=
    if p = 5 then 12614500 else
    if p = 7 then 12134400 else
    if p = 11 then 11113800 else
    if p = 13 then 10834285 else
    if p = 17 then 10736200 else
    if p = 19 then 10932566 else
    if p = 23 then 10736200 else
    if p = 29 then 10736200 else
    if p = 37 then 10414707 else
    if p = 43 then 10271845 else
    if p = 67 then 10174830 else
    if p = 73 then 10148043 else
    if p = 101 then 10174830 else
    if p = 103 then 10119936 else
    if p = 257 then 10043823 else
    if p = 401 then 10027433 else
    if p = 617 then 10023573 else
    if p = 823 then 10023573 else
    if p = 1021 then 10012785 else
    if p = 1459 then 10012785 else
    if p = 2467 then 10007379 else
    if p = 2917 then 10005931 else
    if p = 3083 then 10005044 else
    if p = 4933 then 10003325 else
    0
  let cutoff (p : ℕ) : ℕ :=
    if p = 5 then 23 else
    if p = 7 then 25 else
    if p = 11 then 75 else
    if p = 13 then 168 else
    if p = 17 then 116 else
    if p = 19 then 50 else
    if p = 23 then 66 else
    if p = 29 then 53 else
    if p = 37 then 137 else
    if p = 43 then 458 else
    if p = 67 then 731 else
    if p = 73 then 1566 else
    if p = 101 then 264 else
    if p = 103 then 850 else
    if p = 257 then 3966 else
    if p = 401 then 7841 else
    if p = 617 then 2712 else
    if p = 823 then 1752 else
    if p = 1021 then 6674 else
    if p = 1459 then 3373 else
    if p = 2467 then 6015 else
    if p = 2917 then 7991 else
    if p = 3083 then 11107 else
    if p = 4933 then 15410 else
    0
  let row (i : Fin 24) : ℕ := ([5,7,11,13,17,19,23,29,37,43,67,73,101,103,257,401,617,823,1021,1459,2467,2917,3083,4933] : List ℕ)[i.val]?.getD 0
  let bound (p : ℕ) : ℚ := (caps p : ℚ)/10000000
  let G (p : ℕ) := if (∃ i, row i = p) then min (ordinary p) (bound p) else ordinary p
  have upper (p : ℕ) : G p ≤ ordinary p := by
    dsimp [G]; split_ifs <;> simp
  have ord_mono {p r : ℕ} (hp : 1 < p) (hr : p ≤ r) : ordinary r ≤ ordinary p := by
    have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
    have hr' : (p:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)
      (by linarith : 0 < (p:ℚ)-1)).mpr
    nlinarith
  have cert : ∀ i : Fin 24, let c := row i
      2 ≤ cutoff c ∧ cutoff c < 22*c ∧ w c ≤ bound c ∧
      w c*ordinary (cutoff c) ≤ bound c ∧
      ∀ k : Fin 11, let r := 2*c*k.val-1
        r < cutoff c → 5 ≤ r → r.Prime → w c * G r ≤ bound c := by
    intro i
    fin_cases i <;> decide +kernel
  have plain {c : ℕ} (hc : 5 ≤ c) : w c ≤ ordinary c := by
    have h : (5:ℚ) ≤ c := by exact_mod_cast hc
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<(c:ℚ)^2+1) (by linarith : 0 < (c:ℚ)-1)).mpr
    nlinarith [sq_nonneg (c:ℚ)]
  have base (p : ℕ) (hp : 5 ≤ p) : w p ≤ G p := by
    dsimp [G]
    split_ifs with h
    · obtain ⟨i,rfl⟩ := h
      exact le_min (plain hp) (cert i).2.2.1
    · exact plain hp
  have step (c r : ℕ) (pc : c.Prime) (hc : 5 ≤ c) (pr : r.Prime) (hr : 5 ≤ r)
      (hd : c ∣ r+1) : w c * G r ≤ G c := by
    have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr (by omega)
    have two : 2 ∣ r+1 := (pr.odd_of_ne_two (by omega)).add_one.two_dvd
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two hd
    have kpos : 0 < k := by
      by_contra! no
      have hz : k=0 := by omega
      simp [hz] at hk
    have grow : 2*c ≤ r+1 := by nlinarith only [hk,Nat.mul_le_mul_left (2*c) kpos]
    have wpos : 0 ≤ w c := by dsimp [w]; positivity
    have weak : w c * G r ≤ ordinary c := by
      have cg : (5:ℚ) ≤ c := by exact_mod_cast hc
      have rg : 2*(c:ℚ) ≤ r+1 := by exact_mod_cast grow
      have rr : (5:ℚ) ≤ r := by exact_mod_cast hr
      apply (mul_le_mul_of_nonneg_left (upper r) wpos).trans
      dsimp [w,ordinary]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by exact mul_pos (by positivity) (by linarith) : 0 < ((c:ℚ)^2+1)*((r:ℚ)-1))
        (by linarith : 0 < (c:ℚ)-1)).mpr
      have hrg : 0 ≤ (r:ℚ)+1-2*c := by linarith
      have hfactor : 0 ≤ ((c:ℚ)+1)*((c:ℚ)+1)*((r:ℚ)+1-2*c) := by positivity
      nlinarith only [hfactor,cg,sq_nonneg ((c:ℚ)-1)]
    change w c * G r ≤ (if (∃ i, row i = c) then min (ordinary c) (bound c) else ordinary c)
    split_ifs with h
    · apply le_min weak
      obtain ⟨i,rfl⟩ := h
      by_cases far : cutoff (row i) ≤ r
      · exact ((mul_le_mul_of_nonneg_left (upper r) wpos).trans
          (mul_le_mul_of_nonneg_left (ord_mono (by have := (cert i).1; omega) far) wpos)).trans (cert i).2.2.2.1
      · have tiny : k < 11 := by
          by_contra! big
          have := Nat.mul_le_mul_left (2*row i) big
          have := (cert i).2.1
          omega
        have eq : 2*row i*k-1=r := by omega
        have near := (cert i).2.2.2.2 ⟨k,tiny⟩
        dsimp only at near
        rw [eq] at near
        exact near (by omega) hr pr
    · exact weak
  refine ⟨G,fun p _ hp => base p hp,step,upper,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try exact (by decide +kernel)
  intro p pr lo n5 n7 n11 n13 n17 n19
  by_cases h : 31 ≤ p
  · exact ((upper p).trans (ord_mono (by decide : 1 < 31) h)).trans (by decide +kernel)
  · have finite : ∀ j : Fin 31, j.val.Prime → 5 ≤ j.val → j.val ≠ 5 → j.val ≠ 7 →
        j.val ≠ 11 → j.val ≠ 13 → j.val ≠ 17 → j.val ≠ 19 → j.val=23 ∨ j.val=29 := by decide
    have choices := finite ⟨p,by omega⟩ pr lo n5 n7 n11 n13 n17 n19
    change p=23 ∨ p=29 at choices
    rcases choices with rfl | rfl <;> decide +kernel

end Equipo2Four

end RefinedFour

namespace RefinedFour
namespace Equipo2SquareProduct
open Finset

theorem odd_square_tail (S : Finset ℕ) (odd : ∀ p ∈ S, Odd p) :
    ∀ N : ℕ, 3 ≤ N → (∀ p ∈ S, N ≤ p) →
    (∏ p ∈ S, (1+1/(p:ℚ)^2)) ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro N hN _
    have h : (3:ℚ) ≤ N := by exact_mod_cast hN
    simp only [prod_empty]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  | insert p S small ih =>
    intro N hN hNs
    have hNp := hNs p (mem_insert_self _ _)
    have np : (N:ℚ) ≤ p := by exact_mod_cast hNp
    have n : (3:ℚ) ≤ N := by exact_mod_cast hN
    have hp : (0:ℚ)<p := by linarith
    have denp : 0 < 2*((p:ℚ)-1)-1 := by linarith
    have denn : 0 < 2*((N:ℚ)-1)-1 := by linarith
    have denq : 0 < 2*((p:ℚ)+2-1)-1 := by linarith
    have oddS : ∀ t ∈ S, Odd t := fun t h => odd t (mem_insert_of_mem h)
    have space (t : ℕ) (ht : t ∈ S) : p+2 ≤ t := by
      have := small t ht
      have a := Nat.odd_iff.mp (odd p (mem_insert_self _ _))
      have b := Nat.odd_iff.mp (oddS t ht)
      omega
    have ht := ih oddS (p+2) (by omega) space
    push_cast at ht
    rw [prod_insert (fun h => (lt_irrefl p) (small p h))]
    calc
      _ ≤ (1+1/(p:ℚ)^2)*(2*((p:ℚ)+2-1)/(2*((p:ℚ)+2-1)-1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (2*((p:ℚ)-1))/(2*((p:ℚ)-1)-1) := by
        rw [←mul_div_assoc,div_le_div_iff₀ denq denp]
        field_simp
        nlinarith
      _ ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
        apply (div_le_div_iff₀ denp denn).mpr
        nlinarith


end Equipo2SquareProduct

namespace Equipo2FourSquare
open Finset
private theorem join_blocks (term : ℕ → ℚ) (n : ℕ) :
    (∏ j ∈ range (128*n), term j) =
      ∏ i ∈ range n, ∏ j ∈ range 128, term (128*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.mul_succ,prod_range_add,ih]

private theorem block_certificate (i : ℕ) (hi : i<32) :
    let allowed (p : ℕ) : Bool :=
      if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
    let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
    let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
    (∏ j ∈ range 128, term (128*i+j)) ≤ ((caps[i]?).getD 0 : ℕ)/100000000 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
theorem prime_square_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)^2) ≤ 109438/100000 := by
  let allowed (p : ℕ) : Bool :=
    if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
  have eligible {p : ℕ} (h : p.Prime ∧ 5 ≤ p) : allowed p = true := by
    unfold allowed
    split_ifs with hsmall
    · simpa using h
    · exact beq_iff_eq.mpr (h.1.coprime_iff_not_dvd.mpr (fun hd => hsmall (h.1.dvd_factorial.mp hd)))
  let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
  let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
  let cap (i : ℕ) : ℚ := ((caps[i]?).getD 0 : ℕ)/100000000
  have bnd : ∏ i ∈ range 32, ∏ j ∈ range 128, term (128*i+j) ≤ ∏ i ∈ range 32, cap i := by
    apply prod_le_prod _ (fun i hi => block_certificate i (mem_range.mp hi))
    intro i _
    apply prod_nonneg
    intro j _
    change 0 ≤ (if allowed (128*i+j) then 1+1/((128*i+j:ℕ):ℚ)^2 else 1)
    split <;> positivity
  have cert : (∏ p ∈ (range 4096).filter (fun p => allowed p), (1+1/(p:ℚ)^2)) *
      (8190/8189:ℚ) ≤ 109438/100000 := by
    rw [prod_filter]
    change (∏ p ∈ range (128*32), term p) * _ ≤ _
    rw [join_blocks]
    apply (mul_le_mul_of_nonneg_right bnd (by norm_num : (0:ℚ)≤8190/8189)).trans
    dsimp only [cap,caps]
    decide +kernel
  let w (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  change ∏ p ∈ P, w p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p<4096) w]
  have head : P.filter (fun p => p<4096) ⊆ (range 4096).filter (fun p => allowed p) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h',eligible (hP _ h)⟩
  have h := prod_le_prod_of_subset_of_one_le (f := w) head (fun _ _ => by unfold w; positivity)
    (fun p _ _ => by unfold w; exact le_add_of_nonneg_right (by positivity))
  have t := Equipo2SquareProduct.odd_square_tail (P.filter fun p => ¬p<4096)
    (fun p hp => (hP p (mem_filter.mp hp).1).1.odd_of_ne_two (by have := (mem_filter.mp hp).2; omega))
    4096 (by decide) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  norm_num only [Nat.cast_ofNat, show 2*((4096:ℚ)-1)=8190 by norm_num,
    show (8190:ℚ)-1=8189 by norm_num] at t
  exact (mul_le_mul h t (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))
    (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))).trans cert

end Equipo2FourSquare

end RefinedFour

namespace RefinedFour
namespace AllSimpleCompensation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p) = 2 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + (p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [hp p h]
      exact add_comm _ _
    _ = (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) := Finset.prod_div_distrib _ _
    _ = (2*(n:ℚ))/n := by
      congr 1
      · exact_mod_cast prod_eq_two_mul hn
      · exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    _ = 2 := by field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn.2.ne']


private theorem base_bound {p k b e : ℕ} (bp : 1≤b) (hp : b≤p) (he : k≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(b:ℚ)^k := by
  apply add_le_add_right
  apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (by omega : 0<b)) _)
  exact_mod_cast (Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right (by omega : 0<p) he)

theorem impossible_precise {n a : ℕ} {K : ℚ} (ha3 : 2≤a) {E P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (edef : E=n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1))
    (pdef : P=n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (ha : 13≤n.factorization 2) (he : ¬3∣n ∨ a≤n.factorization 3)
    (budget : ∏ p∈E∪P,(1+1/(p:ℚ)^2) ≤ 109438/100000)
    (potential : ∏ p∈P,((p:ℚ)*(p+1)/(p^2+1)) ≤
      K)
    (bad : (1+1/(2:ℚ)^13)*((1+1/(3:ℚ)^a)*((109438/100000)*K)) < 2) : False := by
  have em (p : ℕ) : p∈E ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p≠1 := by simp [edef]
  have pm (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by simp [pdef]
  have large_mem {p : ℕ} (hp : p.Prime) (h : 0<n.factorization p) : p∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,?_,hn.2.ne'⟩
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at h
    omega
  have pf2 := large_mem Nat.prime_two (by omega)
  have e3 (hd : 3∣n) : a≤n.factorization 3 := he.resolve_left (fun no => no hd)
  have ep : Disjoint E P := disjoint_left.mpr (fun p h k => ((em p).mp h).2.2.2 ((pm p).mp k).2.2)
  have two : 2∉E∪P := by simp [edef,pdef]
  have three : 3∉E∪P := by
    by_cases hd : 3∣n
    · have := e3 hd
      simp [edef,pdef]; omega
    · simp [edef,pdef,Nat.factorization_eq_zero_of_not_dvd hd]
  let D := if 3∣n then insert 3 (E∪P) else E∪P
  have parts : n.primeFactors=insert 2 D := by
    by_cases hd : 3∣n
    · have pf3 := large_mem Nat.prime_three (by have := e3 hd; omega)
      ext p
      simp only [D,if_pos hd,mem_insert,mem_union,em,pm]
      grind
    · have no : 3∉n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      ext p
      simp only [D,if_neg hd,mem_insert,mem_union,em,pm]
      grind
  let c (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  let u (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have up (p : ℕ) : 0 < u p := by unfold u; positivity
  have cp (p : ℕ) : 0 ≤ c p := by unfold c; positivity
  let c3 : ℚ := if 3∣n then c 3 else 1
  have c3pos : 0 ≤ c3 := by unfold c3; split <;> first | exact cp _ | norm_num
  have eq : c 2*(c3*((∏ p∈E,c p)*(∏ p∈P,(1+1/(p:ℚ)))))=2 := by
    have a := abundancy hn
    change ∏ p∈n.primeFactors,c p = _ at a
    have simple : (∏ p∈P,c p) = ∏ p∈P,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      simp [c,((pm p).mp hp).2.2]
    by_cases hd : 3∣n
    · simpa only [parts,D,if_pos hd,prod_insert (by simp [two] : 2∉insert 3 (E∪P)),
        prod_insert three,prod_union ep,simple,c3] using a
    · simpa only [parts,D,if_neg hd,prod_insert two,prod_union ep,simple,c3,one_mul] using a
  have eb : (∏ p∈E,c p) ≤ ∏ p∈E,u p := by
    apply prod_le_prod (fun p _ => cp p)
    intro p hp
    obtain ⟨pf,_,_,ne⟩ := (em p).mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    exact base_bound pp.one_le (le_refl _) (by omega)
  have split_prod : (∏ p∈P,(1+1/(p:ℚ))) = (∏ p∈P,u p)*(∏ p∈P,w p) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors ((pm p).mp hp).1).ne_zero
    have den : (p:ℚ)^2+1≠0 := by positivity
    unfold u w
    field_simp [nz,den]
  have mid := mul_le_mul_of_nonneg_right eb (prod_nonneg (fun p (_ : p∈P) => (by positivity : (0:ℚ)≤1+1/p)))
  conv_rhs at mid => rw [split_prod,←mul_assoc,←prod_union ep]
  have wp : 0 ≤ ∏ p∈P,w p := prod_nonneg (fun p _ => by unfold w; positivity)
  have bound := mid.trans (mul_le_mul budget potential wp (by norm_num))
  have b2 : c 2≤1+1/(2:ℚ)^13 := base_bound (by decide) (le_refl _) ha
  have b3 : c3≤1+1/(3:ℚ)^a := by
    unfold c3
    split
    · exact base_bound (by decide) (le_refl _) (e3 (by assumption))
    · norm_num
  have whole := mul_le_mul b2 (mul_le_mul b3 bound
    (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity))) (by positivity))
    (mul_nonneg c3pos (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity)))) (by positivity)
  rw [eq] at whole
  exact (not_lt_of_ge whole) bad


end AllSimpleCompensation

open Finset

/-- At exponent six the ternary component already uses the simple prime 5.
Consequently its potential can be reduced to the contribution of 5 alone. -/
theorem five_leaves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 13≤n.factorization 2) (six : 6≤n.factorization 3) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    5 ≤ (P.filter (fun z => ∀c∈P, ¬c∣z+1)).card := by
  classical
  intro P
  let L := P.filter (fun z => ∀c∈P, ¬c∣z+1)
  by_contra! low
  have card : L.card≤4 := by exact Nat.le_of_lt_succ low
  let E := n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1)
  let w := fun p : ℕ => (p:ℚ)*(p+1)/(p^2+1)
  have info (p) (hm : p∈E∪P) : p.Prime ∧ 5≤p := by
    have h : p∈n.primeFactors ∧ p≠2 ∧ p≠3 := by
      rcases mem_union.mp hm with e|s
      · obtain ⟨pm,two,three,_⟩ := mem_filter.mp e
        exact ⟨pm,two,three⟩
      · obtain ⟨pm,two,single⟩ := mem_filter.mp s
        exact ⟨pm,two,by rintro rfl; omega⟩
    have pr := Nat.prime_of_mem_primeFactors h.1
    have t := pr.two_le
    have ne4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    obtain ⟨_,t2,t3⟩ := h
    exact ⟨pr,by omega⟩
  have squares := Equipo2FourSquare.prime_square_product (E∪P) info
  have pi (p) (hp:p∈P) := info p (mem_union_right E hp)
  obtain ⟨G,base,edge,_,g5,g7,g11,g13,g17,g19,other⟩ := Equipo2Four.sparse_potential
  let H p := if n.factorization 3=6 ∧ p=5 then w p else G p
  have small (p) : H p≤G p := by
    dsimp only [H]
    split_ifs with cut
    · rw [cut.2]; exact base 5 (by decide) (by decide)
    · exact le_rfl
  have positive (p) (hp:p∈P) : 0<w p := by
    have := (pi p hp).1.pos
    dsimp [w]; positivity
  have bh (p) (hp:p∈P) : w p≤H p := by
    dsimp only [H]
    split_ifs
    · exact le_rfl
    · exact base p (pi p hp).1 (pi p hp).2
  have graph := Equipo2Forest.forest_product P w H positive bh
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.unique_parent hn)
    (by
      intro c hc r hr dv
      by_cases cut : n.factorization 3=6 ∧ c=5
      · rcases cut with ⟨h3,rfl⟩
        obtain ⟨pm,p2,pe⟩ := mem_filter.mp hc
        obtain ⟨rm,_,re⟩ := mem_filter.mp hr
        have three : 3∈n.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr (by omega)
        have du : 5∣1+3^n.factorization 3 := by rw [h3]; decide
        have dr : 5∣1+r^n.factorization r := by simpa only [re,pow_one,add_comm 1 r] using dv
        have eq := OddRayComponents.PrimePrefixForest.unique_component hn pm p2 pe three rm du dr
        have := (pi r hr).2; omega
      · change w c*H r ≤ (if n.factorization 3=6 ∧ c=5 then w c else G c)
        rw [if_neg cut]
        exact (mul_le_mul_of_nonneg_left (small r) (positive c hc).le).trans
          (edge c r (pi c hc).1 (pi c hc).2 (pi r hr).1 (pi r hr).2 dv))
  have lp : L⊆P := filter_subset .. 
  have hi (p) (hp : p∈L) (p5 : p≠5) (p7 : p≠7) (p11 : p≠11)
      (p13 : p≠13) (p19 : p≠19) : H p≤107362/100000 := by
    apply (small p).trans
    by_cases sp : p=17
    · simpa only [sp] using g17
    · exact other p (pi p (lp hp)).1 (pi p (lp hp)).2 p5 p7 p11 p13 sp p19
  have mid (p) (hp:p∈L) (p5:p≠5) (p7:p≠7) : H p≤111138/100000 := by
    by_cases a : p=11
    · exact (small p).trans (a ▸ g11)
    by_cases b : p=13
    · exact (small p).trans (b ▸ g13.trans (by norm_num))
    by_cases c : p=19
    · exact (small p).trans (c ▸ g19.trans (by norm_num))
    exact (hi p hp p5 p7 a b c).trans (by norm_num)
  have pos p (hp:p∈L) : 0≤H p := (positive p (lp hp)).le.trans (bh p (lp hp))
  by_cases sixEq : n.factorization 3=6
  · have small5 : H 5≤6/5 := by norm_num [H,w,sixEq]
    have cap : (∏p∈L,H p) ≤ (6/5)*(121344/100000)*(111138/100000)^2 := by
      by_cases five : 5∈L
      · have size : (L.erase 5).card ≤ 2+1 := by rw [card_erase_of_mem five]; omega
        have b := PrimeFourLeaves.one_spike H (L.erase 5) 7 2 (121344/100000) (111138/100000)
          (fun p h => pos p (mem_of_mem_erase h)) size (by norm_num) (by norm_num)
          ((small 7).trans g7) (fun p hp hp7 => mid p (mem_of_mem_erase hp) (ne_of_mem_erase hp) hp7)
        rw [←mul_prod_erase L H five,mul_assoc]
        exact mul_le_mul small5 b (prod_nonneg fun p h => pos p (mem_of_mem_erase h)) (by norm_num)
      · have b := PrimeFourLeaves.one_spike H L 7 3 (121344/100000) (111138/100000)
          pos card (by norm_num) (by norm_num) ((small 7).trans g7)
          (fun p hp hp7 => mid p hp (fun h => five (h ▸ hp)) hp7)
        exact b.trans (by norm_num)
    exact AllSimpleCompensation.impossible_precise (by decide : 2≤6) hn (E:=E) (P:=P)
      rfl rfl ha (Or.inr sixEq.ge) squares (graph.trans cap) (by norm_num)
  · have cap := PrimeFourLeaves.four_leaf_budget H L card pos ((small 5).trans g5)
        ((small 7).trans g7) ((small 11).trans g11) mid hi
        (fun f t => (mem_filter.mp t).2 5 (lp f) (by decide))
        (fun f t => (mem_filter.mp t).2 7 (lp f) (by decide))
    exact AllSimpleCompensation.impossible_precise (by decide : 2≤7) hn (E:=E) (P:=P)
      rfl rfl ha (Or.inr (by omega)) squares (graph.trans cap) (by norm_num)

end RefinedFour

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1_H3_R1
open Finset OddRayComponents
private theorem conditional_bounds {C : Prop} {Q : ℕ → ℕ → ℕ → Prop}
    (h : C → ∃ k A Y, Q k A Y) : ∃ k A Y, C → Q k A Y := by
  by_cases hc : C
  · obtain ⟨k,A,Y,h⟩ := h hc
    exact ⟨k,A,Y,fun _ => h⟩
  · exact ⟨0,0,0,fun c => (hc c).elim⟩

private theorem joint_growth (f m g s : ℕ → ℕ) (fi : StrictMono f) (gi : StrictMono g)
    (fe : ∀j, f (j+1)+1=m j*f j) (ge : ∀j, g (j+1)+1=s j*g j)
    (R : Finset ℕ) (occ : ∀p∈R,p.Prime ∧ p≠2 ∧
      ((∀N,∃j≥N,p∣m j) ∨ (∀N,∃j≥N,p∣s j))) (a : ℕ) :
    ∃k, ∀n,Erdos1052.IsUnitaryPerfect n →
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      (∀j≤k,f j∈P ∧ g j∈P) → ∀p∈R,a≤n.factorization p := by
  classical
  let Rf := R.filter (fun p => ∀N,∃j≥N,p∣m j)
  let Rg := R.filter (fun p => ∀N,∃j≥N,p∣s j)
  obtain ⟨kf,hf⟩ := PrimePrefixValuations.simultaneous f m fi fe Rf (fun _ => a)
    (fun p hp => ⟨(occ p (mem_filter.mp hp).1).1,(occ p (mem_filter.mp hp).1).2.1⟩)
    (fun p hp => (mem_filter.mp hp).2)
  obtain ⟨kg,hg⟩ := PrimePrefixValuations.simultaneous g s gi ge Rg (fun _ => a)
    (fun p hp => ⟨(occ p (mem_filter.mp hp).1).1,(occ p (mem_filter.mp hp).1).2.1⟩)
    (fun p hp => (mem_filter.mp hp).2)
  refine ⟨max kf kg,?_⟩
  intro n hn P fit p hp
  rcases (occ p hp).2.2 with hit|hit
  · exact hf n hn (fun j hj => by
      obtain ⟨mem,_,e⟩ := mem_filter.mp (fit j (hj.trans (le_max_left ..))).1
      exact ⟨mem,e⟩) p (mem_filter.mpr ⟨hp,hit⟩)
  · exact hg n hn (fun j hj => by
      obtain ⟨mem,_,e⟩ := mem_filter.mp (fit j (hj.trans (le_max_right ..))).2
      exact ⟨mem,e⟩) p (mem_filter.mpr ⟨hp,hit⟩)

private theorem external_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    U ⊆ n.primeFactors → (∀x∈U,x∉P) →
    (∀x∈U,∃p∈P,p∣1+x^n.factorization x) →
    U.card ≤ (P.filter (fun z => ∀c∈P,¬c∣z+1)).card := by
  classical
  intro P hin out hit
  let Q := P.filter (fun c => ∃r∈n.primeFactors \ P,c∣1+r^n.factorization r)
  have bound : U.card ≤ Q.card := by
    apply PrimePrefixForest.charge hn hin
      (fun c hc => mem_filter.mp (mem_filter.mp hc).1)
    intro x hx
    obtain ⟨p,hp,d⟩ := hit x hx
    exact ⟨p,mem_filter.mpr ⟨hp,x,mem_sdiff.mpr ⟨hin hx,out x hx⟩,d⟩,d⟩
  exact bound.trans (PrimePrefixForest.external_simple hn P (fun _ h => mem_filter.mp h))


/-- A repeated large divisor of one fixed component uses a repeated-prime
slot beyond 3, q, and the recurrent multiplier primes. -/
def H1 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ) (g s : ℕ → ℕ),
    let f := fun j => 3*u j+1
    (StrictMono u ∧ (∀j,(f j).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
       (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,f i∣f (j+1)+1 → i=j)) →
    (StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
       (∀i j,g i∣g (j+1)+1 → i=j) ∧ (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)) →
    (∃T : Finset ℕ, T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣s j → r∈T) →
    ∀R : Finset ℕ, ((insert 3 (insert q R)).card ≤ B ∧
      (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣6*v j+2) ∨ (∀N,∃j≥N,p∣s j))) ∧
      ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣6*v j+2 ∨ p∣s j → p∈R) →
    (∃e N : ℕ,∀j≥N,¬2^e∣s j) → (∃r∈R,r.Prime ∧ r≠2 ∧ ∀e N,∃j≥N,r^e∣s j)
    → ∀x∈insert 2 R, (insert 3 (insert q R)).card < B → ∃k A Y : ℕ, ∀n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
      (Erdos1052.IsUnitaryPerfect n ∧ 3∈S ∧ q∈S ∧ q≠3 ∧
        (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
          n.factorization 3 % (2*d)=d) ∧ S.card ≤ B ∧ L.card ≤ W) → 5 ≤ L.card → A<n.factorization 2 →
      (∀r∈R,A<n.factorization r) →
      (∃p∈S,Y<p ∧ p∣1+x^n.factorization x) → ∃j≤k,f j∉P ∨ g j∉P

/-- Every growing source supplies a large simple prime at once. These
divisors are distinct and their number is bounded by the leaf count. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (u v : ℕ → ℕ) (V : ℕ) (g s : ℕ → ℕ),
    let f := fun j => 3*u j+1
    (StrictMono u ∧ (∀j,(f j).Prime) ∧ (∀j,u (j+1)=(6*v j+2)*u j+2*v j) ∧
       (∀j,v j ≤ V) ∧ (∀N,∃j≥N,0<v j) ∧ (∀i j,f i∣f (j+1)+1 → i=j)) →
    (StrictMono g ∧ (∀j,(g j).Prime) ∧ (∀j,g (j+1)+1=s j*g j) ∧
       (∀i j,g i∣g (j+1)+1 → i=j) ∧ (∀i j,f i≠g j ∧ ¬f i∣g j+1 ∧ ¬g j∣f i+1)) →
    (∃T : Finset ℕ, T.card ≤ B+W ∧ ∀j r,r.Prime → r≠2 → r∣s j → r∈T) →
    ∀R : Finset ℕ, ((insert 3 (insert q R)).card ≤ B ∧
      (∀p∈R,p.Prime ∧ p≠2 ∧ ((∀N,∃j≥N,p∣6*v j+2) ∨ (∀N,∃j≥N,p∣s j))) ∧
      ∃N,∀j≥N,∀p,p.Prime → p≠2 → p∣6*v j+2 ∨ p∣s j → p∈R) →
    (∃e N : ℕ,∀j≥N,¬2^e∣s j) → (∃r∈R,r.Prime ∧ r≠2 ∧ ∀e N,∃j≥N,r^e∣s j)
    → R.card+1 ≤ W → ∃k A Y : ℕ, ∀n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀c∈P,¬c∣z+1)
      (Erdos1052.IsUnitaryPerfect n ∧ 3∈S ∧ q∈S ∧ q≠3 ∧
        (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),
          n.factorization 3 % (2*d)=d) ∧ S.card ≤ B ∧ L.card ≤ W) → 5 ≤ L.card → A<n.factorization 2 →
      (∀r∈R,A<n.factorization r) →
      (∀x∈insert 2 R, ∃p∈P,Y<p ∧ p∣1+x^n.factorization x) → ∃j≤k,f j∉P ∨ g j∉P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1.H3 := by
  classical
  intro repeated simple q B W u v V g s f first comp supp R recurs dyadic powers
  let m := fun j => 6*v j+2
  let U := insert 2 R
  let X := insert 3 (insert q R)
  have occ := recurs.2.1
  have rep := repeated q B W u v V g s first comp supp R recurs dyadic powers
  have sim := simple q B W u v V g s first comp supp R recurs dyadic powers
  have rb (x : ℕ) := conditional_bounds (C:=x∈U ∧ X.card<B)
    (fun hx => rep x hx.1 hx.2)
  choose k₁ A₁ Y₁ use₁ using rb
  obtain ⟨k₂,A₂,Y₂,use₂⟩ := conditional_bounds sim
  let Y := max 2 (max (X.sup id) (max (U.sup Y₁) Y₂))
  have xb (x) (hx : x∈U) : 2≤x := by
    rcases mem_insert.mp hx with rfl|hr
    · decide
    · exact (occ x hr).1.two_le
  choose threshold works using fun x hx => ShiftedPowerEscape.eventual_large_prime x Y (xb x hx)
  let limit x := if hx:x∈U then threshold x hx else 0
  let A := max 12 (max (U.sup limit) (max (U.sup A₁) A₂)) + 1
  have fi : StrictMono f := by
    intro i j hij
    have le := first.1 hij
    dsimp [f]
    omega
  have fe (j) : f (j+1)+1=m j*f j := by
    dsimp [f,m]
    rw [first.2.2.1]
    ring
  obtain ⟨k₀,high⟩ := joint_growth f m g s fi comp.1 fe comp.2.2.1 R occ (A+1)
  let K := max k₀ (max (U.sup k₁) k₂)
  refine ⟨K,A,?_⟩
  intro n S P L adm _ above
  obtain ⟨hn,h3,hq,ne,hmod,hB,hW⟩ := adm
  have adm := And.intro hn (And.intro h3 (And.intro hq (And.intro ne (And.intro hmod (And.intro hB hW)))))
  by_contra! fit
  have fit' : ∀j≤K,f j∈P ∧ g j∈P := fit
  have valuations := high n hn (fun j hj => fit' j (hj.trans (le_max_left ..)))
  have twelve : 12≤A := by dsimp [A]; omega
  have h6 : 6≤n.factorization 3 := by
    obtain ⟨d,hd,res⟩ := hmod
    have minimum : ∀ z∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39}:Finset ℕ),6≤z := by decide
    have := minimum d hd
    have := Nat.mod_le (n.factorization 3) (2*d)
    omega
  have five : 5≤L.card := RefinedFour.five_leaves hn (by omega) h6
  have in_support {x : ℕ} (h : 0<n.factorization x) : x∈n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr h.ne'
  have rsub (x) (hx : x∈R) : x∈S := by
    have hh := valuations x hx
    exact mem_filter.mpr ⟨in_support (by omega), (occ x hx).2.1, by omega⟩
  have xsub : X ⊆ S := insert_subset h3 (insert_subset hq (fun _ hx => rsub _ hx))
  have highU (x) (hx : x∈U) : A<n.factorization x := by
    rcases mem_insert.mp hx with rfl|hr
    · exact above
    · exact valuations x hr
  have cap₁ (x) (hx:x∈U) : A₁ x≤A := by
    have := le_sup (f:=A₁) hx
    dsimp [A]
    omega
  have cap₂ : A₂≤A := by dsimp [A]; omega
  have low₁ (x) (hx:x∈U) : k₁ x≤K := by
    have := le_sup (f:=k₁) hx
    dsimp [K]
    omega
  have low₂ : k₂≤K := by dsimp [K]; omega
  by_cases red : ∃x∈U, ∃p∈S,Y<p ∧ p∣1+x^n.factorization x
  · obtain ⟨x,hx,p,hp,big,dv⟩ := red
    have outside : p∉X := by
      intro mem
      have le : p≤X.sup id := le_sup (f:=id) mem
      dsimp [Y] at big
      omega
    have slack : X.card<B := by
      have sub : insert p X ⊆ S := insert_subset hp xsub
      have sz := card_le_card sub
      rw [card_insert_of_notMem outside] at sz
      omega
    have ly : Y₁ x≤Y := by
      have := le_sup (f:=Y₁) hx
      dsimp [Y]
      omega
    obtain ⟨j,hj,miss⟩ := use₁ x ⟨hx,slack⟩ n adm five ((cap₁ x hx).trans_lt above)
      (fun r hr => (cap₁ x hx).trans_lt (valuations r hr)) ⟨p,hp,ly.trans_lt big,dv⟩
    exact miss.elim (fun h => h (fit' j (hj.trans (low₁ x hx))).1)
      (fun h => h (fit' j (hj.trans (low₁ x hx))).2)
  · have all (x) (hx:x∈U) : ∃p∈P,Y<p ∧ p∣1+x^n.factorization x := by
      have t : threshold x hx≤U.sup limit := by
        simpa only [limit,dif_pos hx] using le_sup (f:=limit) hx
      have ta : threshold x hx ≤ A := by dsimp [A]; omega
      obtain ⟨p,pp,big,d⟩ := works x hx _ (ta.trans_lt (highU x hx))
      have p2 : p≠2 := by dsimp [Y] at big; omega
      have xp := in_support (show 0<n.factorization x by have := highU x hx; omega)
      have dv : p∣1+x^n.factorization x := by simpa only [add_comm 1] using d
      have dn : p∣2*n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
        exact dv.trans (dvd_prod_of_mem (fun z => 1+z^n.factorization z) xp)
      have pn := (pp.dvd_mul.mp dn).resolve_left
        (fun dt => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dt))
      have mem := Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩
      refine ⟨p,mem_filter.mpr ⟨mem,p2,?_⟩,big,dv⟩
      by_contra single
      exact red ⟨x,hx,p,mem_filter.mpr ⟨mem,p2,single⟩,big,dv⟩
    have width := external_count hn U
      (fun x hx => in_support (show 0<n.factorization x by have := highU x hx; omega))
      (fun x hx hp => by have := highU x hx; have := (mem_filter.mp hp).2.2; omega)
      (fun x hx => by obtain ⟨p,hp,_,d⟩ := all x hx; exact ⟨p,hp,d⟩)
    have two : 2∉R := fun h => (occ 2 h).2.1 rfl
    have room : R.card+1≤W := by
      have sz : U.card = R.card+1 := card_insert_of_notMem two
      change U.card≤L.card at width
      omega
    have ly : Y₂≤Y := by dsimp [Y]; omega
    obtain ⟨j,hj,miss⟩ := use₂ room n adm five (cap₂.trans_lt above)
      (fun r hr => cap₂.trans_lt (valuations r hr))
      (fun x hx => by obtain ⟨p,hp,big,d⟩ := all x hx; exact ⟨p,hp,ly.trans_lt big,d⟩)
    exact miss.elim (fun h => h (fit' j (hj.trans low₂)).1) (fun h => h (fit' j (hj.trans low₂)).2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H2_R1_H3_R1

