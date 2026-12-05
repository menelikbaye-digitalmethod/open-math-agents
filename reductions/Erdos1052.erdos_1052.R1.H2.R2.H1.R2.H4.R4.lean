import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

/-!
# Chains of odd unitary prime powers

For each full odd component x, count the full odd components dividing x+1.
Distinct rows cannot use the same full component. Hence the number of rows
with at least two children is bounded by the number with none. Every start
of a chain with successor 2x−1 is either in one of these two classes or has
one child different from (x+1)/2. Bounds on two exceptional row counts suffice.

A chain beginning at r must stop by index φ(r), since Euler's theorem would
make that term divisible by r. The distinct components are pairwise coprime.
The reciprocal abundancy telescopes on each chain, yielding a uniform bound
on the binary component from the number of chains.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R4 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R4

/-- A block records its least base and the reciprocal of its abundancy. -/
private structure Block where
  base : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def Block.weight (w : Block) : ℚ := (w.v : ℚ) / w.u
private def cap (r : ℕ) := 2^r*(r+1)
private def Block.Good (w : Block) : Prop :=
  0 < w.v ∧ w.v < w.u ∧ w.u ≤ cap w.base ∧ w.base*(w.u-w.v) ≤ 2*w.u

private theorem weight_pos {w : Block} (h : w.Good) : 0 < w.weight := by
  unfold Block.weight
  exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.1.trans h.2.1)

private theorem weight_lt {w : Block} (h : w.Good) : w.weight < 1 := by
  unfold Block.weight
  apply (div_lt_one (by exact_mod_cast h.1.trans h.2.1 : (0:ℚ)<w.u)).mpr
  exact_mod_cast h.2.1

private theorem weighted_loss (L : List Block) (T : ℕ)
    (hg : ∀ w ∈ L, w.Good) (hb : ∀ w ∈ L, T ≤ w.base) :
    (T : ℚ)*(1-(L.map Block.weight).prod) ≤ 2*L.length := by
  induction L with
  | nil => simp
  | cons w L ih =>
    have good := hg w (by simp)
    have tail := ih (fun x hx => hg x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
    have one := weight_lt good
    have pos := weight_pos good
    have hd : T*(w.u-w.v) ≤ 2*w.u :=
      (Nat.mul_le_mul_right _ (hb w (by simp))).trans good.2.2.2
    have huv := good.2.1.le
    have hd' : (T : ℚ)*((w.u:ℚ)-w.v) ≤ 2*w.u  := by
      have hh : (T:ℚ)*((w.u-w.v:ℕ):ℚ) ≤ 2*w.u := by exact_mod_cast hd
      simpa only [Nat.cast_sub huv] using hh
    have wu : (0:ℚ)<w.u := by exact_mod_cast good.1.trans good.2.1
    have piece : (T:ℚ)*(1-w.weight) ≤ 2 := by
      unfold Block.weight
      apply (le_of_mul_le_mul_right (a := (w.u:ℚ)) _ wu)
      field_simp
      nlinarith
    have loss := mul_le_mul_of_nonneg_left tail pos.le
    have mulLen := mul_le_mul_of_nonneg_right one.le (show (0:ℚ) ≤ 2*L.length by positivity)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [piece,loss,mulLen]

private theorem block_bound (k M : ℕ) : ∃ B : ℕ, ∀ (L : List Block) (a b : ℕ),
    L.length ≤ k → 0 < a → a ≤ M → 0 < b → b ≤ M →
    (∀ w ∈ L, w.Good) → (L.map Block.weight).prod = (a : ℚ)/b →
    ∀ w ∈ L, w.base ≤ B := by
  induction k generalizing M with
  | zero =>
    refine ⟨0, fun L a b hk _ _ _ _ _ _ w hw => ?_⟩
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp_all
  | succ k ih =>
    let T := 2*(k+1)*M+1
    obtain ⟨B,hB⟩ := ih (M*cap T)
    refine ⟨max T B, fun L a b hk ha ham hb hbm hg E w hw => ?_⟩
    have hsmall : ∃ x ∈ L, x.base ≤ T := by
      by_contra! hl
      have ht := weighted_loss L T hg (fun x hx => (hl x hx).le)
      rw [E] at ht
      have prodlt : (L.map Block.weight).prod < 1 := by
        have leone (K : List Block) (g : ∀ x ∈ K, x.Good) : (K.map Block.weight).prod ≤ 1 := by
          induction K with
          | nil => simp
          | cons y K ih =>
            have gy := g y (by simp)
            simp only [List.map_cons,List.prod_cons]
            exact (mul_le_mul_of_nonneg_left (ih (fun z hz => g z (by simp [hz]))) (weight_pos gy).le).trans (by simpa using (weight_lt gy).le)
        rw [((List.perm_cons_erase hw).map Block.weight).prod_eq]
        simp only [List.map_cons,List.prod_cons]
        exact (mul_le_mul_of_nonneg_left (leone _ (fun z hz => hg z (List.mem_of_mem_erase hz))) (weight_pos (hg w hw)).le).trans_lt (by simpa using weight_lt (hg w hw))
      rw [E] at prodlt
      have bp : (0:ℚ)<b := by exact_mod_cast hb
      have hab : a < b := by exact_mod_cast (div_lt_one bp).mp prodlt
      have ht' := mul_le_mul_of_nonneg_right ht bp.le
      field_simp at ht'
      have diff : (T:ℚ)*b ≤ (T:ℚ)*a+2*L.length*b := by nlinarith only [ht']
      have hh : T*b ≤ T*a+2*L.length*b := by exact_mod_cast diff
      have h1 := Nat.mul_le_mul_left T (show a+1 ≤ b by omega)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hbm
      dsimp only [T] at *
      nlinarith only [hh,h1,h2]
    obtain ⟨x,hx,xs⟩ := hsmall
    by_cases he : w = x
    · exact he ▸ xs.trans (le_max_left _ _)
    have gx := hg x hx
    have cx : x.u ≤ cap T := gx.2.2.1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) xs) (by omega))
    have E' := (List.perm_cons_erase hx).map Block.weight
    have ee := E'.prod_eq
    simp only [List.map_cons,List.prod_cons] at ee
    have ux : (0:ℚ)<x.u := by exact_mod_cast gx.1.trans gx.2.1
    have vx : (0:ℚ)<x.v := by exact_mod_cast gx.1
    have bp : (0:ℚ)<b := by exact_mod_cast hb
    have rem : ((L.erase x).map Block.weight).prod = ((a*x.u:ℕ):ℚ)/(b*x.v:ℕ) := by
      rw [E] at ee
      change (a:ℚ)/b = ((x.v:ℚ)/x.u) * ((L.erase x).map Block.weight).prod at ee
      push_cast
      field_simp at ee ⊢
      nlinarith only [ee]
    apply le_trans _ (le_max_right _ _)
    exact hB (L.erase x) (a*x.u) (b*x.v) (by rw [List.length_erase_of_mem hx]; omega)
      (Nat.mul_pos ha (gx.1.trans gx.2.1)) (Nat.mul_le_mul ham cx)
      (Nat.mul_pos hb gx.1) (Nat.mul_le_mul hbm (gx.2.1.le.trans cx))
      (fun z hz => hg z (List.mem_of_mem_erase hz)) rem w ((List.mem_erase_of_ne he).mpr hw)

private def node (r j : ℕ) := 2^j*(r-1)+1
private def unitWeight (p : ℕ) : ℚ := (p:ℚ)/(p+1)
private def starts (P : Finset ℕ) := P.filter (fun p => (p+1)/2 ∉ P)

private lemma node_zero {r : ℕ} (hr : 1 ≤ r) : node r 0 = r := by
  simp [node]; omega
private lemma node_step (r j : ℕ) : node r (j+1)+1 = 2*node r j := by
  simp [node,pow_succ]; ring
private lemma node_inj {r : ℕ} (hr : 2 ≤ r) : StrictMono (node r) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp : 0 < 2^j*(r-1) := Nat.mul_pos (by positivity) (by omega)
  have := node_step r j
  dsimp [node] at *
  omega
private lemma no_return {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) (lo : 2 ≤ r)
    (ho : Odd r) (pair : (↑P : Set ℕ).Pairwise Nat.Coprime) :
    node r r.totient ∉ P := by
  have cop := Nat.coprime_two_left.mpr ho
  have modp := Nat.ModEq.pow_totient cop
  have eq := (modp.mul_right (r-1)).add_right 1
  have dvd : r ∣ node r r.totient := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [node, Nat.ModEq, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self] using eq
  have gt : r < node r r.totient := by
    calc
      r = node r 0 := (node_zero (by omega)).symm
      _ < _ := node_inj lo (Nat.totient_pos.mpr (by omega))
  intro hit
  have hc := pair hr hit gt.ne
  have := hc.gcd_eq_one
  rw [Nat.gcd_eq_left dvd] at this
  omega

private def chainBlock (r j : ℕ) : Block := ⟨r,2^j*(r+1),node r j⟩
private lemma chain_good {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) : (chainBlock r j).Good := by
  have hr1 : r-1+1 = r := by omega
  have hp : 0 < (2:ℕ)^j := by positivity
  have eq := congrArg ((2^j) * ·) hr1
  have eq' : 2^j*(r+1) = (2^j*(r-1)+1)+(2*2^j-1) := by
    have hh : 2*2^j-1+1=2*2^j := by omega
    nlinarith only [eq,hh]
  change 0 < 2^j*(r-1)+1 ∧ 2^j*(r-1)+1 < 2^j*(r+1) ∧ 2^j*(r+1) ≤ 2^r*(r+1) ∧ _
  refine ⟨by omega, by omega, Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj), ?_⟩
  change r*(2^j*(r+1)-(2^j*(r-1)+1)) ≤ 2*(2^j*(r+1))
  have cancel : 2^j*(r+1)-(2^j*(r-1)+1) = 2*2^j-1 := by omega
  rw [cancel]
  nlinarith only [Nat.mul_le_mul_left r (Nat.sub_le (2*2^j) 1),Nat.zero_le (2^j)]

private lemma chain_weight {r : ℕ} (hr : 2 ≤ r) (j : ℕ) :
    ∏ t ∈ Finset.range (j+1), unitWeight (node r t) = (chainBlock r j).weight := by
  induction j with
  | zero => simp [chainBlock,Block.weight,node_zero (by omega : 1 ≤ r),unitWeight]
  | succ j ih =>
    rw [Finset.prod_range_succ,ih]
    have step : (node r (j+1):ℚ)+1 = 2*(node r j:ℚ) := by exact_mod_cast node_step r j
    simp only [chainBlock, Block.weight,unitWeight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [step]
    have hpos : (0:ℚ)<node r j := by exact_mod_cast (show 0 < node r j by simp [node])
    field_simp


private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p ∧ Odd p)
    (pair : (↑P : Set ℕ).Pairwise Nat.Coprime) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      obtain ⟨lo,odd⟩ := hP r hr
      have minr : ∀ p ∈ P, r ≤ p := fun p hp => P.min'_le _ hp
      have stop : ∃ t, node r t ∉ P := ⟨r.totient, no_return hr lo odd pair⟩
      let t := Nat.find stop
      have miss : node r t ∉ P := Nat.find_spec stop
      have upper : t ≤ r := (Nat.find_min' stop (no_return hr lo odd pair)).trans (Nat.totient_le r)
      have before : ∀ j < t, node r j ∈ P := fun j hj => not_not.mp (Nat.find_min stop hj)
      have root0 := node_zero (r := r) (by omega)
      have ht : 0 < t := by
        by_contra! h
        have zt : t=0 := by omega
        exact miss (by simpa only [zt,root0] using hr)
      let C := (Finset.range t).image (node r)
      have sub : C ⊆ P := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact before _ (Finset.mem_range.mp hj)
      have rootC : r ∈ C := root0 ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr ht)
      let Q := P \ C
      have strict : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h.symm ▸ hr)).2 rootC⟩
      obtain ⟨L,len,good,prod⟩ := ih Q strict (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)
        (fun _ hx _ hy ne => pair (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 ne)
      have roots : starts Q ⊆ (starts P).erase r := by
        intro p h
        obtain ⟨hp,hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hpP,hpC⟩ := Finset.mem_sdiff.mp hp
        refine Finset.mem_erase.mpr ⟨fun e => hpC (e ▸ rootC), Finset.mem_filter.mpr ⟨hpP, ?_⟩⟩
        intro hpred
        have predC : (p+1)/2 ∈ C := by
          by_contra hno
          exact hn (Finset.mem_sdiff.mpr ⟨hpred,hno⟩)
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp predC
        have step := node_step r j
        have po := Nat.odd_iff.mp (hP _ hpP).2
        have next : node r (j+1) = p := by omega
        have hlt := Finset.mem_range.mp hj
        by_cases hit : j+1=t
        · exact miss (by simpa [← hit,next] using hpP)
        · exact hpC (next ▸ Finset.mem_image_of_mem (node r) (Finset.mem_range.mpr (by omega : j+1<t)))
      have rstart : r ∈ starts P := Finset.mem_filter.mpr ⟨hr, fun h => by have := minr _ h; omega⟩
      let j := t-1
      have tj : t=j+1 := by dsimp [j]; omega
      have rootLen := Finset.card_le_card roots
      rw [Finset.card_erase_of_mem rstart] at rootLen
      have nonzero := Finset.card_pos.mpr (show (starts P).Nonempty from ⟨r,rstart⟩)
      have cg := chain_good (r := r) (j := j) lo (by omega)
      refine ⟨chainBlock r j :: L, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | h
        · exact cg
        · exact good _ h
      · have cw : ∏ p ∈ C, unitWeight p = (chainBlock r j).weight := by
          dsimp only [C]
          rw [Finset.prod_image (node_inj lo).injective.injOn,tj]
          exact chain_weight lo j
        simp only [List.map_cons,List.prod_cons,prod,← cw]
        exact (mul_comm _ _).trans (Finset.prod_sdiff sub)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst P
      exact ⟨[],by simp,by simp,by simp⟩
private def single (z : ℕ) : Block := ⟨z,z+1,z⟩
private lemma single_good {z : ℕ} (hz : 0 < z) : (single z).Good := by
  have hp : 1 ≤ (2:ℕ)^z := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) z)
  refine ⟨hz,Nat.lt_succ_self _,?_,?_⟩
  · change z+1 ≤ 2^z*(z+1)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (z+1) hp
  · change z*((z+1)-z) ≤ 2*(z+1)
    simp; omega

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private def oddPowers (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).image (fun p => p^n.factorization p)

private def fullChildren (P : Finset ℕ) (x : ℕ) := P.filter (fun y => y ∣ x+1)

private lemma comp_lower {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 < p^n.factorization p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have e := pp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  exact one_lt_pow₀ pp.one_lt e.ne'

private lemma comp_inj (n : ℕ) :
    Set.InjOn (fun p => p^n.factorization p) (↑(n.primeFactors.erase 2) : Set ℕ) := by
  intro p hp q hq eq
  by_contra ne
  have pm := Finset.mem_of_mem_erase hp
  have qm := Finset.mem_of_mem_erase hq
  have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors pm) (Nat.prime_of_mem_primeFactors qm)).mpr ne
  have h := ((hc.pow_left (n.factorization p)).pow_right (n.factorization q)).gcd_eq_one
  change p^n.factorization p = q^n.factorization q at eq
  rw [← eq, Nat.gcd_self] at h
  exact (comp_lower pm).ne' h

private theorem all_blocks {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) :
    ∃ L : List Block, L.length ≤ (starts (oddPowers n)).card + 1 ∧
      (∀ w ∈ L, w.Good) ∧ (L.map Block.weight).prod = 1/2 ∧ single (2^n.factorization 2) ∈ L := by
  classical
  let P := oddPowers n
  have vals (x : ℕ) (hx : x ∈ P) : 2 ≤ x ∧ Odd x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    exact ⟨comp_lower mem, ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne).pow⟩
  have pair : (↑P : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hpq := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).mpr (show p ≠ q from fun h => ne (by rw [h]))
    exact (hpq.pow_left _).pow_right _
  obtain ⟨L,hl,hg,hprod⟩ := chain_partition P vals pair
  let b := single (2^n.factorization 2)
  refine ⟨b :: L,by simpa [P] using Nat.add_le_add_right hl 1, ?_, ?_, by simp [b]⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact single_good (by positivity)
    · exact hg _ h
  · have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
    simp only [List.map_cons, List.prod_cons, hprod]
    have eb : b.weight = unitWeight (2^n.factorization 2) := by
      simp [b,single,Block.weight,unitWeight]
    rw [eb]
    change unitWeight (2^n.factorization 2) * (∏ p ∈ oddPowers n, unitWeight p) = 1/2
    rw [oddPowers, Finset.prod_image (comp_inj n)]
    rw [Finset.mul_prod_erase _ (fun p => unitWeight (p^n.factorization p)) two]
    simp only [unitWeight,Finset.prod_div_distrib]
    have top : (∏ p ∈ n.primeFactors, ((p^n.factorization p:ℕ):ℚ)) = n := by
      exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    have bot : (∏ p ∈ n.primeFactors, (((p^n.factorization p:ℕ):ℚ)+1)) = 2*n := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (p^n.factorization p+1)) = 2*n by
        simpa [Nat.add_comm] using prod_eq_two_mul hn)
    rw [top,bot]
    have hnq : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp

private theorem count_starts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (starts (oddPowers n)).card ≤
      2*((oddPowers n).filter (fun x => (fullChildren (oddPowers n) x).card = 0)).card +
      ((oddPowers n).filter (fun x => (fullChildren (oddPowers n) x).card = 1 ∧ (x+1)/2 ∉ oddPowers n)).card := by
  classical
  let P := oddPowers n
  have disj : (↑P : Set ℕ).PairwiseDisjoint (fullChildren P) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨zm,zx⟩ := Finset.mem_filter.mp hz
    have zy := (Finset.mem_filter.mp hz').2
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp zm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q2,qm⟩ := Finset.mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors qm
    have pt : p ≠ t := fun h => ne (by rw [h])
    have sub : ({p,t} : Finset ℕ) ⊆ n.primeFactors := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_of_mem_erase hp
      · simpa only [Finset.mem_singleton.mp hv] using Finset.mem_of_mem_erase ht
    have div := Finset.prod_dvd_prod_of_subset ({p,t} : Finset ℕ) n.primeFactors
      (fun v : ℕ => 1+v^n.factorization v) sub
    rw [Finset.prod_pair pt,prod_eq_two_mul hn] at div
    have twice : q^(n.factorization q+n.factorization q) ∣ 2*n := by
      rw [pow_add]
      apply Dvd.dvd.trans _ div
      exact Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using zx) (by simpa only [Nat.add_comm] using zy)
    have cop := (Nat.coprime_primes qp Nat.prime_two).mpr q2
    have lim := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left _).dvd_of_dvd_mul_left twice)
    have pos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    omega
  have budget : ∑ x ∈ P, (fullChildren P x).card ≤ P.card := by
    rw [← Finset.card_biUnion disj]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp h).1
  have point (x : ℕ) (hx : x ∈ P) :
      (1:ℕ)+(if x ∈ starts P then 1 else 0) ≤ (fullChildren P x).card +
        2*(if (fullChildren P x).card = 0 then 1 else 0) +
        (if (fullChildren P x).card = 1 ∧ (x+1)/2 ∉ P then 1 else 0) := by
    simp only [starts,Finset.mem_filter,hx,true_and]
    by_cases he : (x+1)/2 ∈ P <;> by_cases h0 : (fullChildren P x).card = 0 <;>
      by_cases h1 : (fullChildren P x).card = 1 <;> simp [he,h0,h1] <;> first | omega | exact Finset.card_pos.mp (by omega)
  have sum := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, smul_eq_mul, mul_one] at sum
  have hrsub : starts P ⊆ P := Finset.filter_subset _ _
  have filtR : P.filter (fun a => a ∈ starts P) = starts P :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hrsub)
  rw [filtR] at sum
  change P.card + (starts P).card ≤ (∑ x ∈ P, (fullChildren P x).card) +
    2*(P.filter (fun x => (fullChildren P x).card = 0)).card +
    (P.filter (fun x => (fullChildren P x).card = 1 ∧ (x+1)/2 ∉ P)).card at sum
  change (starts P).card ≤ 2*(P.filter (fun x => (fullChildren P x).card = 0)).card +
    (P.filter (fun x => (fullChildren P x).card = 1 ∧ (x+1)/2 ∉ P)).card
  omega

def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) →
    (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let P := (n.primeFactors.erase 2).image (fun p => p^n.factorization p)
    (P.filter (fun x => (P.filter (fun y => y ∣ x+1)).card = 0)).card ≤ A

def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (Odd (n.factorization 3) → 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2) →
    (Even (n.factorization 3) → (1 + 3 ^ n.factorization 3).factorization 2 = 1) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    let P := (n.primeFactors.erase 2).image (fun p => p^n.factorization p)
    (P.filter (fun x => (P.filter (fun y => y ∣ x+1)).card = 1 ∧ (x+1)/2 ∉ P)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H4 := by
  rintro ⟨K,hK⟩ ⟨M,hM⟩
  obtain ⟨B,hB⟩ := block_bound (2*K+M+1) 2
  refine ⟨B, ?_⟩
  intro n hn hsq ho h3 hq
  dsimp only
  intro hsum hodd heven hcard hR
  have hzero := hK n hn hsq ho h3 hq hsum hodd heven hcard hR
  have hone := hM n hn hsq ho h3 hq hsum hodd heven hcard hR
  change ((oddPowers n).filter (fun x => (fullChildren (oddPowers n) x).card = 0)).card ≤ K at hzero
  change ((oddPowers n).filter (fun x => (fullChildren (oddPowers n) x).card = 1 ∧ (x+1)/2 ∉ oddPowers n)).card ≤ M at hone
  have roots := count_starts hn
  have htwo : 2 ∣ n := by
    have vpos : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      obtain ⟨k,hk⟩ := ho
      omega
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr vpos
  obtain ⟨L,len,good,prod,member⟩ := all_blocks hn htwo
  have bd := hB L 1 2 (by omega) (by decide) (by decide) (by decide) (by decide) good prod _ member
  change 2^n.factorization 2 ≤ B at bd
  rw [Nat.factorization_def n Nat.prime_two] at bd
  exact Nat.lt_two_pow_self.le.trans bd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R4
