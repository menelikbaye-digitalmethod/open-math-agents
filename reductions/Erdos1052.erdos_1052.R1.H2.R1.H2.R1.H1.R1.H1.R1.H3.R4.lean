import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Counting starts of Cunningham chains of the second kind

Write P for the odd primes occurring once in n. Maximal chains in P with
successor 2p-1 partition P. For a chain starting at r and ending at
2^j(r-1)+1, the reciprocal abundancy telescopes to
(2^j(r-1)+1)/(2^j(r+1)). Fermat's theorem gives j < r-1. In a product of
boundedly many such blocks and individual prime-power components with
abundancy exactly two, the bases are uniformly bounded. The proof bounds
the least base using the loss in the reciprocal product, removes its block,
and inducts on the number of blocks.

For each p in P, its children are the primes in P dividing p+1. Each child
has at most one parent by the unitary product identity. Away from simple
primes p = 3 mod 4 and simple primes supplying a repeated odd prime, every
vertex has at least one child and every chain start has at least two. This
bounds the number of starts by twice the number of exceptions. With at
most twenty repeated odd primes, two counts suffice: the 3-mod-4 vertices
and, for each repeated target, the simple 1-mod-4 primes supplying it.

The twenty-prime estimate is the project's thick-kernel product comparison
from the R2 reduction of this target.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R4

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
private lemma fermat_stop {r : ℕ} (hr : r.Prime) (ho : r ≠ 2) : ¬ (node r (r-1)).Prime := by
  have cop := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm ho)
  have modp := Nat.ModEq.pow_card_sub_one_eq_one hr cop
  have eq := (modp.mul_right (r-1)).add_right 1
  have lo := hr.two_le
  have dvd : r ∣ node r (r-1) := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [node]
    simpa only [Nat.ModEq,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self] using eq
  have gt : r < node r (r-1) := by
    rw [← node_zero (by omega : 1 ≤ r)] at ⊢
    conv_rhs => rw [node_zero (by omega : 1 ≤ r)]
    exact node_inj lo (by omega)
  intro h
  exact (Nat.ne_of_lt gt) ((Nat.prime_dvd_prime_iff_eq hr h).mp dvd)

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



private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      obtain ⟨prime,odd⟩ := hP r hr
      have lo := prime.two_le
      have minr : ∀ p ∈ P, r ≤ p := fun p hp => P.min'_le _ hp
      have stop : ∃ t, node r t ∉ P := ⟨r-1, fun h => fermat_stop prime odd (hP _ h).1⟩
      let t := Nat.find stop
      have miss : node r t ∉ P := Nat.find_spec stop
      have upper : t ≤ r-1 := Nat.find_min' stop (fun h => fermat_stop prime odd (hP _ h).1)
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
        have po := Nat.odd_iff.mp ((hP _ hpP).1.odd_of_ne_two (hP _ hpP).2)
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


open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private def simplePrimes (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
private def fourDivisors (n : ℕ) := (simplePrimes n).filter (fun p => 4 ∣ p+1)
private def single (z : ℕ) : Block := ⟨z,z+1,z⟩
private lemma single_good {z : ℕ} (hz : 0 < z) : (single z).Good := by
  have hp : 1 ≤ (2:ℕ)^z := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) z)
  refine ⟨hz,Nat.lt_succ_self _,?_,?_⟩
  · change z+1 ≤ 2^z*(z+1)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (z+1) hp
  · change z*((z+1)-z) ≤ 2*(z+1)
    simp; omega

private theorem all_blocks {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h2 : 2 ∣ n) :
    ∃ L : List Block, L.length ≤ (starts (simplePrimes n)).card + S.card+1 ∧
      (∀ w ∈ L, w.Good) ∧ (L.map Block.weight).prod = 1/2 ∧ single (2^n.factorization 2) ∈ L := by
  classical
  let P := simplePrimes n
  let D := n.primeFactors \ P
  let comp := fun p => p^n.factorization p
  have sub : P ⊆ n.primeFactors := Finset.filter_subset _ _
  have Pprop : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  obtain ⟨L,hl,hg,he⟩ := chain_partition P Pprop
  have twoD : 2 ∈ D := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩,
    fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
  have cover : D ⊆ insert 2 S := by
    intro p hp
    obtain ⟨hm,hpP⟩ := Finset.mem_sdiff.mp hp
    by_cases eq : p=2
    · simp [eq]
    have prime := Nat.prime_of_mem_primeFactors hm
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have ne : n.factorization p ≠ 1 := fun e => hpP (Finset.mem_filter.mpr ⟨hm,eq,e⟩)
    exact Finset.mem_insert_of_mem ((hs p).mpr ⟨prime,eq,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  let K := D.toList.map (fun p => single (comp p))
  have hk : K.length ≤ S.card+1 := by
    simpa [K] using (Finset.card_le_card cover).trans (Finset.card_insert_le ..)
  have pos : ∀ p ∈ n.primeFactors, 0 < comp p := fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  change L.length ≤ (starts (simplePrimes n)).card at hl
  refine ⟨K++L,by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
      exact single_good (pos _ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1)
    · exact hg w hh
  · have ek : (K.map Block.weight).prod = ∏ p ∈ D, unitWeight (comp p) := by
      simp [K,List.map_map,Function.comp_def,Block.weight,single,unitWeight,Finset.prod_map_toList]
    have ep : ∏ p ∈ P, unitWeight p = ∏ p ∈ P, unitWeight (comp p) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [comp,(Finset.mem_filter.mp hp).2.2]
    rw [List.map_append,List.prod_append,ek,he,ep,Finset.prod_sdiff sub]
    simp only [unitWeight,Finset.prod_div_distrib]
    have top : (∏ p ∈ n.primeFactors, (comp p:ℚ)) = n := by
      exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    have bot : (∏ p ∈ n.primeFactors, ((comp p:ℚ)+1)) = 2*n := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (comp p+1)) = 2*n by
        simpa [comp,Nat.add_comm] using prod_eq_two_mul hn)
    rw [top,bot]
    have hnq : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨2,Finset.mem_toList.mpr twoD,rfl⟩)


private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

/-- Simple 1-mod-4 prime components supplying a particular repeated prime. -/
private def suppliers (n q : ℕ) := (simplePrimes n).filter (fun p => p%4=1 ∧ q ∣ p+1)

private theorem roots_via_suppliers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (B : ℕ)
    (hb : ∀ q ∈ S, (suppliers n q).card ≤ B) :
    (starts (simplePrimes n)).card ≤ 2*((fourDivisors n).card + S.card*B) := by
  classical
  let P := simplePrimes n
  let D := fourDivisors n ∪ S.biUnion (suppliers n)
  let children (p : ℕ) := P.filter (fun q => q ∣ p+1)
  have hD : D ⊆ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hq).1
  have disj : (↑P : Set ℕ).PairwiseDisjoint children := by
    intro p hp r hr ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨qm,qp⟩ := Finset.mem_filter.mp hq
    obtain ⟨qn,q2,qe⟩ := Finset.mem_filter.mp qm
    obtain ⟨pn,_,pe⟩ := Finset.mem_filter.mp hp
    obtain ⟨rn,_,re⟩ := Finset.mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors qn
    have no : ¬ q^2 ∣ n := by rw [prime.pow_dvd_iff_le_factorization hn.2.ne',qe]; decide
    have clash := collision hn pn rn ne re prime q2 no (Finset.mem_filter.mp hq').2
    exact clash (by simpa only [pe,pow_one] using qp)
  have sumle : ∑ p ∈ P, (children p).card ≤ P.card := by
    rw [← Finset.card_biUnion disj]
    exact Finset.card_le_card (by
      intro q hq
      obtain ⟨p,_,hc⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hc).1)
  have localDegree (p : ℕ) (hp : p ∈ P) (notD : p ∉ D) :
      1 ≤ (children p).card ∧ (p ∈ starts P → 2 ≤ (children p).card) := by
    obtain ⟨pm,p2,pe⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors pm
    have pge := prime.two_le
    have po := Nat.odd_iff.mp (prime.odd_of_ne_two p2)
    have hfour : ¬ 4 ∣ p+1 := fun hd => notD (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hp,hd⟩))
    have hmod : p%4=1 := by omega
    let x := (p+1)/2
    have hx : 2*x=p+1 := by dsimp [x]; omega
    have xo : ¬ 2 ∣ x := by omega
    have xgt : 1 < x := by omega
    have balance : p+1 ∣ 2*n := by
      rw [← prod_eq_two_mul hn]
      simpa only [pe,pow_one,Nat.add_comm 1 p] using
        (Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) pm)
    have xd : x ∣ p+1 := ⟨2,by omega⟩
    have facts {q : ℕ} (hq : q.Prime) (hd : q ∣ x) : q ∈ children p ∧ ¬ q^2 ∣ x := by
      have q2 : q ≠ 2 := fun e => xo (e ▸ hd)
      have d := hd.trans xd
      have cop := (Nat.coprime_primes hq Nat.prime_two).mpr q2
      have qn := cop.dvd_of_dvd_mul_left (d.trans balance)
      have no : ¬ q^2 ∣ n := fun sq => notD (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q,(hs q).mpr ⟨hq,q2,sq⟩, Finset.mem_filter.mpr ⟨hp,hmod,d⟩⟩))
      have eq : n.factorization q=1 := by
        rw [hq.pow_dvd_iff_le_factorization hn.2.ne'] at no
        have := hq.factorization_pos_of_dvd hn.2.ne' qn
        omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩,q2,eq⟩,d⟩,
        fun sq => no ((cop.pow_left 2).dvd_of_dvd_mul_left ((sq.trans xd).trans balance))⟩
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    obtain ⟨mem,nosq⟩ := facts qp qd
    refine ⟨Finset.card_pos.mpr ⟨q,mem⟩, fun start => ?_⟩
    have notx : x ∉ P := (Finset.mem_filter.mp start).2
    obtain ⟨d,hd⟩ := qd
    have dn : d ≠ 1 := by
      rintro rfl
      exact notx (by simpa [hd] using (Finset.mem_filter.mp mem).1)
    obtain ⟨v,vp,vd⟩ := Nat.exists_prime_and_dvd dn
    have dvx : d ∣ x := ⟨q,by simpa only [Nat.mul_comm d q] using hd⟩
    have neq : q ≠ v := by
      rintro rfl
      apply nosq
      rw [hd,pow_two]
      exact Nat.mul_dvd_mul_left q vd
    exact Finset.one_lt_card.mpr ⟨q,mem,v,(facts vp (vd.trans dvx)).1,neq⟩
  have point (p : ℕ) (hp : p ∈ P) :
      (1:ℕ)+(if p ∈ starts P then 1 else 0) ≤
        (children p).card + 2*(if p ∈ D then 1 else 0) := by
    by_cases hd : p ∈ D
    · split_ifs <;> omega
    · obtain ⟨h1,h2⟩ := localDegree p hp hd
      split_ifs <;> simp_all
  have sum := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, smul_eq_mul, mul_one] at sum
  have hrsub : starts P ⊆ P := Finset.filter_subset _ _
  have filtR : P.filter (fun a => a ∈ starts P) = starts P :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hrsub)
  have filtD : P.filter (fun a => a ∈ D) = D :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hD)
  rw [filtR,filtD] at sum
  change P.card + (starts P).card ≤ (∑ p ∈ P, (children p).card) + 2*D.card at sum
  have capD : D.card ≤ (fourDivisors n).card + S.card*B :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul S _ B hb) _)
  change (starts P).card ≤ _
  omega

private theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ)
    (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h₁ := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h₂ := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem card_le_twenty (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! hc
  have hcard : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hsmall := (product_bounds S (fun z => 24 / (z : ℚ)) (by intros; positivity)).1
  have hlarge := (product_bounds S (fun z => 5 / (z : ℚ)) (by intros; positivity)).2
  have hcompare : ∏ z ∈ S, (1 + 24 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hadm z hz
    have hpos : 0 < (z : ℚ) := by linarith
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) hpos.le]
  have hsum : (∑ z ∈ S, 24 / (z : ℚ)) = (24 / 5) * ∑ z ∈ S, 5 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsum] at hsmall
  have hb : (∑ z ∈ S, 5 / (z : ℚ)) ≤ 5 / 12582 := by
    linarith [hsmall.trans (hcompare.trans hupper)]
  have hp : 0 ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hb)]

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => 4 ∣ p+1)).card ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → ∀ q ∈ S, ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => p%4=1 ∧ q ∣ p+1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨K,hK⟩ ⟨M,hM⟩
  obtain ⟨B,hB⟩ := block_bound (2*(K+20*M)+21) 2
  refine ⟨B, ?_⟩
  intro n hn hsq S hs hadm hupper h4 h3 h5 h7 h19 hres h16 hmod h31 hsmall h223 h991 h1783 h48 hthick
  have hc := card_le_twenty S (fun z hz => (hadm z hz).2) hupper hthick
  have count := hK n hn hsq S hs hadm hupper h4 h3 h5 h7 h19 hres h16 hmod h31 hsmall h223 h991 h1783 h48 hthick hc
  have suppliersBound := hM n hn hsq S hs hadm hupper h4 h3 h5 h7 h19 hres h16 hmod h31 hsmall h223 h991 h1783 h48 hthick hc
  change (fourDivisors n).card ≤ K at count
  change ∀ q ∈ S, (suppliers n q).card ≤ M at suppliersBound
  have roots := roots_via_suppliers hn hs M suppliersBound
  have two : 2 ∣ n := by
    have vpos : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      exact (by decide : 1 ≤ 48).trans h48
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr vpos
  obtain ⟨L,len,good,prod,member⟩ := all_blocks hn hs two
  have lengthBound : L.length ≤ 2*(K+20*M)+21 := by
    have sm := Nat.mul_le_mul_right M hc
    clear * - count sm hc len roots
    omega
  have baseBound := hB L 1 2 lengthBound (by decide) (by decide) (by decide) (by decide) good (by exact prod) _ member
  change 2^n.factorization 2 ≤ B at baseBound
  rw [Nat.factorization_def n Nat.prime_two] at baseBound
  exact (Nat.le_of_lt (show padicValNat 2 n < 2^(padicValNat 2 n) from Nat.lt_two_pow_self)).trans baseBound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R4
