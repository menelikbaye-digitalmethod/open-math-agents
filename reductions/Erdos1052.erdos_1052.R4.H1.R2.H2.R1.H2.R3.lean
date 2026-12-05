import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1
/-!
# Whole prime-power components and unitary divisors

Credit: @OortCloudd. The chain block estimates and partition adapt
@Pixelstorm44's work on simple primes in PR 44637. Here the vertices are full prime powers.
Euler's theorem terminates every chain even for composite vertices. A half-shift coprime to its
complement contains all its prime powers in full. These full components are
disjoint across coprime rows. Boundedly many remaining rows imply finiteness.
A weighted product bound also forces positive mass away from 3 when 16 divides n.

Removing any bounded number of dyadic intervals and multiplicative-order
classes still leaves positive reciprocal mass among the overlapping rows of
every sufficiently large solution. The classes may vary with the solution.
The proof uses the forest above the surviving shared rows. Its complement
has boundedly many chain starts, so its inverse abundancy has a rational gap
above one half. In the forest, the reciprocal of x−1 decreases at least
geometrically along each selected edge. Large intervals and large order
classes cannot supply the missing mass.

At any size cutoff, exterior overlapping components carry at least a third
of the reciprocal shifted weight of exterior components. Here exterior means
that the base does not divide the binary shift. Explicit estimates control
the loss on removing the seed, including the whole power-of-two exponent
branch a ≥ 8.

We also study the odd primes dividing two different factors in the divisor-sum
identity. At odd binary exponent, every solution other than six has sum of
reciprocals of these distinct primes at least 17/1553. The Mersenne-chain
estimate is related to S. W. Graham, Unitary perfect numbers with squarefree
odd part, Fibonacci Quarterly 27 (1989), 317–322. Here components can have
arbitrary exponents. If no odd prime is shared and a ≥ 5, then a is 2
modulo 4 and the exponents of 3 and 7 are both one. For odd a with 3 unshared, each
positive power of an exponent prime congruent to 5 modulo 6 lies below a
shared prime of the binary shift. Repeated factors among these exponent
primes force additional distinct shared primes outside a. If exactly one odd
prime is shared, the only possible such exponent prime is 5, with multiplicity
one, and its presence forces the shared prime to be 11. The unrestricted
finiteness conjecture remains open.
-/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R3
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



private theorem component_stop (P : Finset ℕ) {r : ℕ} (hr : r ∈ P) (big : 2 < r)
    (odd : Odd r) (sep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.Coprime b) :
    node r r.totient ∉ P := by
  have modr := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)
  have eq := (modr.mul_right (r-1)).add_right 1
  have dv : r ∣ node r r.totient := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [node,Nat.ModEq,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ r),Nat.mod_self] using eq
  have tot : 0 < r.totient := Nat.totient_pos.mpr (by omega)
  have lt : r < node r r.totient := by
    calc r = node r 0 := (node_zero (by omega)).symm
         _ < node r r.totient := node_inj (by omega : 2 ≤ r) tot
  intro mem
  have cop := sep r hr _ mem lt.ne
  have one := Nat.eq_one_of_dvd_coprimes cop (dvd_refl r) dv
  omega

private theorem chain_partition (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p ∧ Odd p)
    (sep : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → r.Coprime s) :
    ∃ L : List Block, L.length ≤ (starts P).card ∧ (∀ w ∈ L, w.Good) ∧
      (L.map Block.weight).prod = ∏ p ∈ P, unitWeight p := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let r := P.min' hne
      have hr : r ∈ P := P.min'_mem hne
      obtain ⟨big,odd⟩ := hP r hr
      have lo : 2 ≤ r := by omega
      have minr : ∀ p ∈ P, r ≤ p := fun p hp => P.min'_le _ hp
      have absent := component_stop P hr big odd sep
      have stop : ∃ t, node r t ∉ P := ⟨r.totient, absent⟩
      let t := Nat.find stop
      have miss : node r t ∉ P := Nat.find_spec stop
      have upper : t ≤ r := (Nat.find_min' stop absent).trans (Nat.totient_le r)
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
        (fun p hp q hq => sep p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1)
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


private abbrev oddBases (n : ℕ) := n.primeFactors.erase 2
private abbrev comp (n p : ℕ) := p ^ n.factorization p
private abbrev halfRow (n p : ℕ) := (comp n p+1)/2
private abbrev components (n : ℕ) := (oddBases n).image (comp n)

/-- Odd components whose half-shift shares a prime with the complementary factor of n. -/
private abbrev sharedRows (n : ℕ) : Finset ℕ :=
  (oddBases n).filter (fun p => ¬(halfRow n p).Coprime (n / halfRow n p))

private lemma component_data {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    2 < comp n p ∧ Odd (comp n p) := by
  obtain ⟨p2,pf⟩ := Finset.mem_erase.mp pm
  have pr := Nat.prime_of_mem_primeFactors pf
  have ep := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors pf)
  have le : p ≤ comp n p := by
    simpa using Nat.pow_le_pow_right pr.pos (show 1 ≤ n.factorization p from ep)
  have := pr.two_le
  exact ⟨by omega,(pr.odd_of_ne_two p2).pow⟩

private lemma component_separated {n x y : ℕ} (hx : x ∈ components n) (hy : y ∈ components n)
    (ne : x ≠ y) : x.Coprime y := by
  obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp hy
  have dif : p ≠ q := fun h => ne (h ▸ rfl)
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp pm).2)
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2)).mpr dif).pow_left _).pow_right _

private lemma row_product {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n) :
    n = halfRow n p * ∏ r ∈ n.primeFactors.erase p, (comp n r+1) := by
  have eq := Finset.mul_prod_erase n.primeFactors (fun r => comp n r+1) (Finset.mem_erase.mp pm).2
  have bal : (∏ r ∈ n.primeFactors, (comp n r+1)) = 2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have odd := Nat.odd_iff.mp (component_data h.2.ne' pm).2
  have twice : comp n p+1 = 2 * halfRow n p := by dsimp only [halfRow]; omega
  rw [bal,twice,Nat.mul_assoc] at eq
  omega

private lemma half_pos {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    1 < halfRow n p := by
  have := (component_data hn pm).1
  dsimp only [halfRow]
  omega

private lemma other_row_dvd {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n)
    (rm : r ∈ n.primeFactors) (ne : r ≠ p) : comp n r+1 ∣ n / halfRow n p := by
  let t := ∏ q ∈ n.primeFactors.erase p, (comp n q+1)
  have eq : n = halfRow n p*t := row_product h pm
  have quo : n / halfRow n p = t := by
    calc n / halfRow n p = (halfRow n p*t) / halfRow n p := congrArg (· / halfRow n p) eq
         _ = t := Nat.mul_div_cancel_left _ (by have := half_pos h.2.ne' pm; omega)
  rw [quo]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne,rm⟩)

private lemma half_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n) :
    halfRow n p ∣ n := ⟨_,row_product h pm⟩

private lemma even_fails {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ oddBases n)
    (many : 1 < (oddBases n).card) (even : 2 ∣ halfRow n p) : p ∈ sharedRows n := by
  obtain ⟨r,rm,ne⟩ := Finset.exists_mem_ne many p
  have odd := (component_data h.2.ne' rm).2
  have d : 2 ∣ comp n r+1 := by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩
  exact Finset.mem_filter.mpr ⟨pm,fun cop => by
    have bad := Nat.eq_one_of_dvd_coprimes cop even
      (d.trans (other_row_dvd h pm (Finset.mem_erase.mp rm).2 ne))
    omega⟩

private lemma whole_power {n x q : ℕ} (hn : n ≠ 0) (xd : x ∣ n)
    (cop : x.Coprime (n/x)) (qm : q ∈ x.primeFactors) :
    x.factorization q = n.factorization q := by
  have eq : x*(n/x)=n := Nat.mul_div_cancel' xd
  have xn : x ≠ 0 := fun z => hn (by simpa [z] using eq.symm)
  have yn : n/x ≠ 0 := fun z => hn (by simpa [z] using eq.symm)
  have qd := Nat.dvd_of_mem_primeFactors qm
  have pr := Nat.prime_of_mem_primeFactors qm
  have nd : ¬ q ∣ n/x := fun dv => pr.ne_one (Nat.eq_one_of_dvd_coprimes cop qd dv)
  have ex := congrArg (fun u : ℕ => u.factorization q) eq
  simpa [Nat.factorization_mul xn yn,Nat.factorization_eq_zero_of_not_dvd nd] using ex

private lemma other_half_dvd_shift {n p : ℕ} (hn : n ≠ 0) (pm : p ∈ oddBases n) :
    halfRow n p ∣ comp n p+1 := by
  obtain ⟨k,eq⟩ := (component_data hn pm).2
  exact ⟨2,by dsimp only [halfRow]; omega⟩

/-- A clean row uses every prime power in its half in full. Each child has
just one such parent in the divisor-sum product. -/
private abbrev feeds (n q p : ℕ) : Prop :=
  p ∈ oddBases n ∧ p ∉ sharedRows n ∧ q ∈ (halfRow n p).primeFactors

private lemma feeds_data {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (e : feeds n q p) :
    q ∈ oddBases n ∧ comp n q ∣ halfRow n p := by
  obtain ⟨pm,clean,qm⟩ := e
  have dv := Nat.dvd_of_mem_primeFactors qm
  have odd : q ≠ 2 := fun eq => clean (even_fails h pm many (eq ▸ dv))
  have cp : (halfRow n p).Coprime (n / halfRow n p) :=
    Classical.not_not.mp (fun bad => clean (Finset.mem_filter.mpr ⟨pm,bad⟩))
  have hx := whole_power h.2.ne' (half_dvd h pm) cp qm
  refine ⟨Finset.mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors qm,dv.trans (half_dvd h pm),h.2.ne'⟩⟩,?_⟩
  change q^n.factorization q ∣ _
  rw [←hx]; exact Nat.ordProj_dvd .. 

private lemma feeds_unique {n p r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (e : feeds n q p) (f : feeds n q r) : p=r := by
  by_contra ne
  have cp : (halfRow n p).Coprime (n / halfRow n p) :=
    Classical.not_not.mp (fun bad => e.2.1 (Finset.mem_filter.mpr ⟨e.1,bad⟩))
  have dv := Nat.dvd_of_mem_primeFactors f.2.2
  have clash := Nat.eq_one_of_dvd_coprimes cp (Nat.dvd_of_mem_primeFactors e.2.2)
    (dv.trans ((other_half_dvd_shift h.2.ne' f.1).trans
      (other_row_dvd h e.1 (Finset.mem_erase.mp f.1).2 (Ne.symm ne))))
  exact (Nat.prime_of_mem_primeFactors e.2.2).ne_one clash

private noncomputable def aboveRows (n : ℕ) (E : Finset ℕ) : Finset ℕ := by
  classical exact (oddBases n).filter (fun p => ∃ r∈E, Relation.ReflTransGen (feeds n) r p)

private lemma mem_aboveRows {n p : ℕ} {E : Finset ℕ} : p ∈ aboveRows n E ↔
    p ∈ oddBases n ∧ ∃ r∈E, Relation.ReflTransGen (feeds n) r p := by
  classical exact Finset.mem_filter

private lemma above_closed {n p q : ℕ} {E : Finset ℕ} (qm : q ∈ aboveRows n E)
    (e : feeds n q p) : p ∈ aboveRows n E := by
  obtain ⟨_,r,rm,reach⟩ := mem_aboveRows.mp qm
  exact mem_aboveRows.mpr ⟨e.1,r,rm,reach.tail e⟩

private lemma above_child {n p : ℕ} {E : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (pm : p ∈ aboveRows n E) (miss : p ∉ E) :
    ∃ q∈aboveRows n E, feeds n q p := by
  obtain ⟨_,r,rm,reach⟩ := mem_aboveRows.mp pm
  rcases reach.cases_tail with eq|⟨q,rq,qp⟩
  · exact (miss (eq ▸ rm)).elim
  · exact ⟨q,mem_aboveRows.mpr ⟨(feeds_data h many qp).1,r,rm,rq⟩,qp⟩

/-- Along a selected edge the reciprocal of x−1 drops by at least a
factor of two. Injectivity charges the entire sum to the starting rows. -/
private lemma above_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (E : Finset ℕ) (sub : E ⊆ oddBases n) :
    (∑ p∈aboveRows n E, 1/((comp n p:ℚ)-1)) ≤ 2*∑p∈E,1/((comp n p:ℚ)-1) := by
  classical
  let T := aboveRows n E
  let w := fun p => 1/((comp n p:ℚ)-1)
  have et : E ⊆ T := fun p m => mem_aboveRows.mpr ⟨sub m,p,m,.refl⟩
  have non (p) (pm : p∈T) : 0 ≤ w p := by
    have z : (2:ℚ)<comp n p := by exact_mod_cast (component_data h.2.ne' (mem_aboveRows.mp pm).1).1
    dsimp [w]; exact div_nonneg (by norm_num) (by linarith)
  have child (p) (pm : p∈T\E) : ∃q∈T,feeds n q p :=
    above_child h many (Finset.mem_sdiff.mp pm).1 (Finset.mem_sdiff.mp pm).2
  choose! f mem edge using child
  have inj : Set.InjOn f ↑(T\E) := by
    intro p pm r rm eq
    exact feeds_unique h (edge p pm) (eq ▸ edge r rm)
  have point (p) (pm : p∈T\E) : 2*w p ≤ w (f p) := by
    have e := edge p pm
    have d := (feeds_data h many e).2
    have le := Nat.le_of_dvd (by have := half_pos h.2.ne' e.1; omega) d
    change comp n (f p) ≤ (comp n p+1)/2 at le
    have pct : 2*(comp n (f p):ℚ) ≤ (comp n p:ℚ)+1 := by exact_mod_cast (show 2*comp n (f p) ≤ comp n p+1 by omega)
    have x : (2:ℚ)<comp n p := by exact_mod_cast (component_data h.2.ne' e.1).1
    have y : (2:ℚ)<comp n (f p) := by exact_mod_cast (component_data h.2.ne' (feeds_data h many e).1).1
    dsimp only [w]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have embed : (T\E).image f ⊆ T := by
    intro x xm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm; exact mem p pm
  have estimate : 2*(∑p∈T\E,w p) ≤ ∑p∈T,w p := calc
    _ = ∑p∈T\E,2*w p := Finset.mul_sum ..
    _ ≤ ∑p∈T\E,w (f p) := Finset.sum_le_sum point
    _ = ∑p∈(T\E).image f,w p := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg embed (fun p pm _ => non p pm)
  have parts := Finset.sum_sdiff et (f:=w)
  change (∑p∈T,w p) ≤ 2*∑p∈E,w p
  linarith

/-- In any collection closed under all children of clean rows, branching
is bounded by the shared rows inside that collection. -/
private lemma core_starts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (sub : P ⊆ oddBases n)
    (closed : ∀ {p q}, p∈P → feeds n q p → q∈P) :
    (starts (P.image (comp n))).card ≤ 2*(P.filter (fun p => p ∈ sharedRows n)).card := by
  classical
  let C := P.image (comp n)
  let D := P.filter (fun p => p ∈ sharedRows n)
  let R := P.filter (fun p => halfRow n p ∉ C)
  have transfer : starts C ⊆ R.image (comp n) := by
    intro x xm
    obtain ⟨cm,miss⟩ := Finset.mem_filter.mp xm
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp cm
    subst x
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨pm,miss⟩,rfl⟩
  have sizeR := (Finset.card_le_card transfer).trans Finset.card_image_le
  let children := fun p : ℕ => if p ∈ D then (∅ : Finset ℕ) else (halfRow n p).primeFactors
  have hD : D ⊆ P := Finset.filter_subset _ _
  have clean {p} (pm : p∈P) (miss : p∉D) : p∉sharedRows n :=
    fun m => miss (Finset.mem_filter.mpr ⟨pm,m⟩)
  have cp {p} (pm : p∈P) (miss : p∉D) : (halfRow n p).Coprime (n/halfRow n p) :=
    Classical.not_not.mp (fun bad => clean pm miss (Finset.mem_filter.mpr ⟨sub pm,bad⟩))
  have edge {p q} (pm : p∈P) (qm : q∈children p) : feeds n q p := by
    by_cases bad : p∈D
    · simp [children,bad] at qm
    · exact ⟨sub pm,clean pm bad,by simpa only [children,if_neg bad] using qm⟩
  have childIn {p q : ℕ} (pm : p∈P) (qm : q∈children p) : q∈P := closed pm (edge pm qm)
  have disj : (↑P : Set ℕ).PairwiseDisjoint children := by
    intro p pm r rm ne
    exact Finset.disjoint_left.mpr (fun _ qp qr => ne (feeds_unique h (edge pm qp) (edge rm qr)))
  have budget : (∑ p ∈ P, (children p).card) ≤ P.card := by
    rw [← Finset.card_biUnion disj]
    apply Finset.card_le_card
    intro q qm
    obtain ⟨p,pm,qp⟩ := Finset.mem_biUnion.mp qm
    exact childIn pm qp
  have degree (p) (pm : p ∈ P) (good : p ∉ D) :
      1 ≤ (children p).card ∧ (p ∈ R → 2 ≤ (children p).card) := by
    let v := halfRow n p
    have vp : 1 < v := half_pos h.2.ne' (sub pm)
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
    have qm : q ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,qd,by omega⟩
    have fam : children p = v.primeFactors := by simp only [children,if_neg good,v]
    have cc := Finset.card_pos.mpr (show (children p).Nonempty from ⟨q,fam ▸ qm⟩)
    refine ⟨cc,fun root => ?_⟩
    by_contra! no
    obtain ⟨z,zs⟩ := Finset.card_eq_one.mp (by omega : (children p).card = 1)
    have qz : q=z := by simpa [← fam,zs] using qm
    subst z
    have only : v.primeFactors = {q} := fam ▸ zs
    have eq := Nat.prod_primeFactors_pow_factorization (by omega : v ≠ 0)
    rw [only,Finset.prod_singleton] at eq
    have full := whole_power h.2.ne' (half_dvd h (sub pm)) (cp pm good) qm
    have mem := childIn pm (fam ▸ qm)
    apply (Finset.mem_filter.mp root).2
    exact Finset.mem_image.mpr ⟨q,mem,by simpa only [comp,← full] using eq.symm⟩
  have point (p : ℕ) (pm : p ∈ P) : 1+(if p ∈ R then 1 else 0) ≤
      (children p).card + 2*(if p ∈ D then 1 else 0) := by
    by_cases bad : p ∈ D
    · split_ifs <;> omega
    · obtain ⟨lo,more⟩ := degree p pm bad
      split_ifs <;> simp_all
  have sum := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const,smul_eq_mul,mul_one] at sum
  have ri : P.filter (fun p => p ∈ R) = R :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  have di : P.filter (fun p => p ∈ D) = D :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hD)
  rw [ri,di] at sum
  change P.card + R.card ≤ (∑ p ∈ P, (children p).card)+2*D.card at sum
  change (starts C).card ≤ 2*D.card
  omega

/-- At most twice as many halving-chain starts as rows with a shared factor,
apart from the possible single odd component. -/
theorem component_starts_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (starts (components n)).card ≤ 2*(sharedRows n).card+1 := by
  classical
  by_cases many : 1 < (oddBases n).card
  · have b := core_starts h (oddBases n) (fun _ m => m) (fun _ e => (feeds_data h many e).1)
    have id : (oddBases n).filter (fun p => p∈sharedRows n)=sharedRows n :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
    rw [id] at b
    exact b.trans (Nat.le_succ _)
  · have small : (starts (components n)).card ≤ (oddBases n).card :=
      (Finset.card_le_card (Finset.filter_subset ..)).trans Finset.card_image_le
    omega

private lemma inverse_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, unitWeight (comp n p)) = 1/2 := by
  have num := Nat.prod_primeFactors_pow_factorization h.2.ne'
  have den : (∏ p∈n.primeFactors,(comp n p+1))=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  simp only [unitWeight,Finset.prod_div_distrib]
  have d := congrArg (Nat.cast : ℕ → ℚ) den
  have u := congrArg (Nat.cast : ℕ → ℚ) num
  push_cast at u d
  change (∏ p∈n.primeFactors,((p ^ n.factorization p : ℕ):ℚ)) / _ = _
  push_cast
  rw [←u]
  rw [d]
  have pos : (n:ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  field_simp

private lemma odd_component_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) :
    unitWeight (comp n 2) * (∏ x ∈ components n, unitWeight x) = 1/2 := by
  have inj := (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n).mono (show (↑(oddBases n) : Set ℕ) ⊆ ↑n.primeFactors from Finset.erase_subset _ _)
  rw [show (∏ x ∈ components n,unitWeight x) = ∏ p ∈ oddBases n,unitWeight (comp n p) from Finset.prod_image inj]
  exact (Finset.mul_prod_erase n.primeFactors (fun p => unitWeight (comp n p)) two).trans (inverse_product h)

/-- A bound on the number of shared rows bounds the full binary component. -/
theorem bounded_binary_of_shared_rows (k : ℕ) : ∃ B : ℕ, ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (sharedRows n).card ≤ k → n.factorization 2 ≤ B := by
  obtain ⟨B,cap⟩ := block_bound (2*k+2) 2
  refine ⟨B,?_⟩
  intro n h hk
  by_cases two : 2 ∈ n.primeFactors
  · have prop (x) (xm : x ∈ components n) : 2 < x ∧ Odd x := by
      obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp xm
      exact component_data h.2.ne' pm
    obtain ⟨L,len,good,prod⟩ := chain_partition (components n) prop
      (fun _ hm _ hn ne => component_separated hm hn ne)
    let w := single (comp n 2)
    have wg : w.Good := single_good (pow_pos (by decide) _)
    have whole : ((w::L).map Block.weight).prod = (1:ℚ)/2 := by
      simp only [List.map_cons,List.prod_cons,prod]
      simpa only [w,single,Block.weight,unitWeight,Nat.cast_add,Nat.cast_one] using odd_component_product h two
    have bound := component_starts_le h
    have le := cap (w::L) 1 2 (by simp only [List.length_cons]; omega)
      (by decide) (by decide) (by decide) (by decide)
      (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ wg) (good z))
      whole w (by simp)
    change comp n 2 ≤ B at le
    exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans le
  · have nd : ¬2 ∣ n := fun dv => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,h.2.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    omega

private lemma odd_card_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (oddBases n).card ≤ n.factorization 2 + 1 := by
  have dv : 2^(oddBases n).card ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq h,← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p pm => by
      obtain ⟨t,eq⟩ := (component_data h.2.ne' pm).2
      exact ⟨t+1,by change 1+comp n p=_; omega⟩)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset ..))
  have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) h.2.ne')).mp dv
  rw [Nat.factorization_mul (by decide) h.2.ne',Finsupp.add_apply,Nat.prime_two.factorization] at le
  simpa [add_comm] using le

/-- Finitely many unitary perfect numbers have at most k odd half-shifts
sharing a prime with the complementary factor of n. -/
theorem finite_of_shared_rows (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ((n.primeFactors.erase 2).filter
      (fun p => let v := (p^n.factorization p+1)/2
                ¬v.Coprime (n/v))).card ≤ k}.Finite := by
  obtain ⟨B,ub⟩ := bounded_binary_of_shared_rows k
  apply (OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (B+2)).subset
  rintro n ⟨h,hk⟩
  refine ⟨h,?_⟩
  have c := odd_card_bound h
  have b := ub h hk
  have small : n.primeFactors.card ≤ (n.primeFactors.erase 2).card+1 := by
    by_cases m : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_add_one m]
    · simp [Finset.erase_eq_of_notMem m]
  change n.primeFactors.card ≤ B+2
  change (n.primeFactors.erase 2).card ≤ n.factorization 2+1 at c
  omega

theorem finite_iff_uniform_shared_rows : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ k : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (sharedRows n).card ≤ k := by
  constructor
  · intro fin
    obtain ⟨k,cap⟩ := (fin.image (fun n => (sharedRows n).card)).bddAbove
    exact ⟨k,fun n h => cap ⟨n,h,rfl⟩⟩
  · rintro ⟨k,cap⟩
    exact (finite_of_shared_rows k).subset (fun n h => ⟨h,cap n h⟩)

private def reserve (x : ℕ) : ℚ := ((x:ℚ)-1)/x
private def endpointWeight (x : ℕ) : ℚ := ((x:ℚ)-1)/(x+1)

private lemma one_child {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (pm : p ∈ oddBases n) (clean : p ∉ sharedRows n) :
    ∃ q ∈ oddBases n, q ∣ halfRow n p ∧ comp n q ∣ halfRow n p := by
  have pos := half_pos h.2.ne' pm
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : halfRow n p ≠ 1)
  have q2 : q ≠ 2 := fun eq => clean (even_fails h pm many (eq ▸ dv))
  have m := Nat.mem_primeFactors.mpr ⟨pr,dv,(show halfRow n p ≠ 0 by omega)⟩
  have cp : (halfRow n p).Coprime (n / halfRow n p) :=
    Classical.not_not.mp (fun b => clean (Finset.mem_filter.mpr ⟨pm,b⟩))
  have eq := whole_power h.2.ne' (half_dvd h pm) cp m
  refine ⟨q,Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pr,dv.trans (half_dvd h pm),h.2.ne'⟩⟩,dv,?_⟩
  change q ^ n.factorization q ∣ _
  rw [←eq]
  exact Nat.ordProj_dvd ..

/-- If 3 is a full component, 9 is excluded. The resulting gap on edges into
5 allows improved weights at 5 and then at 3. -/
private def potential (n x : ℕ) : ℚ :=
  if 3 ∈ components n ∧ x=3 then 3/4 else
    if 3 ∈ components n ∧ x=5 then 9/10 else reserve x

private lemma potential_ge (n x : ℕ) : reserve x ≤ potential n x := by
  unfold potential
  split_ifs with u v
  · rw [u.2]; norm_num [reserve]
  · rw [v.2]; norm_num [reserve]
  · rfl

private lemma potential_le_one (n x : ℕ) (hx : 2 < x) : potential n x ≤ 1 := by
  unfold potential
  split_ifs
  · norm_num
  · norm_num
  · have z : (2:ℚ) < x := by exact_mod_cast hx
    dsimp [reserve]; apply (div_le_one (by linarith)).mpr; linarith

private lemma edge_gain {n x y : ℕ} (xm : x ∈ components n) (xx : 2 < x) (yy : 2 < y)
    (div : y ∣ (x+1)/2) (odd : Odd x) :
    potential n y ≤ unitWeight x * potential n x := by
  have hpos : 0 < (x+1)/2 := by omega
  have ly := Nat.le_of_dvd hpos div
  have lq : 2*(y:ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast (show 2*y ≤ x+1 by omega)
  have xr : (2:ℚ) < x := by exact_mod_cast xx
  have yr : (2:ℚ) < y := by exact_mod_cast yy
  have wp : 0 ≤ unitWeight x := by unfold unitWeight; positivity
  have id : unitWeight x * reserve x = endpointWeight x := by
    dsimp [unitWeight,reserve,endpointWeight]; field_simp
  have base : endpointWeight x ≤ unitWeight x * potential n x :=
    id ▸ mul_le_mul_of_nonneg_left (potential_ge n x) wp
  by_cases three : 3 ∈ components n
  · by_cases y3 : y=3
    · subst y
      by_cases x5 : x=5
      · subst x; norm_num [unitWeight,potential, three]
      · have ox := Nat.odd_iff.mp odd
        have large : 7 ≤ x := by omega
        rw [show potential n 3=3/4 by simp [potential,three]]
        apply le_trans _ base
        dsimp [endpointWeight]
        apply (le_div_iff₀ (by linarith)).mpr
        have : (7:ℚ) ≤ x := by exact_mod_cast large
        linarith
    · by_cases y5 : y=5
      · subst y
        have n9 : x ≠ 9 := by
          rintro rfl
          have bad := component_separated three xm (by decide : 3 ≠ 9)
          norm_num [Nat.Coprime] at bad
        have ox := Nat.odd_iff.mp odd
        obtain ⟨j,je⟩ := div
        have large : 19 ≤ x := by omega
        rw [show potential n 5=9/10 by norm_num [potential,three]]
        apply le_trans _ base
        dsimp [endpointWeight]
        apply (le_div_iff₀ (by linarith)).mpr
        have : (19:ℚ) ≤ x := by exact_mod_cast large
        linarith
      · rw [show potential n y = reserve y by simp [potential,y3,y5]]
        apply le_trans _ base
        dsimp [reserve,endpointWeight]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith only [lq]
  · rw [show potential n y = reserve y by simp [potential,three]]
    apply le_trans _ base
    dsimp [reserve,endpointWeight]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [lq]

private theorem product_on_closed_rows {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (S D₀ : Finset ℕ) (subS : S ⊆ oddBases n)
    (cover : ∀p∈S, p∉D₀ → ∃q∈S,comp n q ∣ halfRow n p) :
    (∏p∈S.filter (fun p => p∈D₀),unitWeight (comp n p)*potential n (comp n p)) ≤
      ∏p∈S,unitWeight (comp n p) := by
  classical
  let D := S.filter (fun p => p ∈ D₀)
  let G := S.filter (fun p => p ∉ D₀)
  let t := fun p => potential n (comp n p)
  let w := fun p => unitWeight (comp n p)
  let d := fun p => w p*t p
  change (∏ p∈D,d p) ≤ ∏p∈S,w p
  choose! f mem le using fun p (m : p ∈ G) => cover p (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2
  have inj : Set.InjOn f ↑G := by
    intro p pm r rm eq
    by_contra ne
    obtain ⟨sm,clean⟩ := Finset.mem_filter.mp pm
    have om := subS sm
    have orm := subS (Finset.mem_filter.mp rm).1
    have fm := subS (mem p pm)
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp fm).2
    have dv : f p ∣ halfRow n r := (Nat.dvd_ordProj_of_dvd h.2.ne' pr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp fm).2)).trans (eq ▸ le r rm)
    have co := dv.trans ((other_half_dvd_shift h.2.ne' orm).trans
      (other_row_dvd h om (Finset.mem_erase.mp orm).2 (Ne.symm ne)))
    exact (Nat.not_dvd_ordCompl pr h.2.ne') (co.trans
      (Nat.div_dvd_div_left (half_dvd h om) (le p pm)))
  have pos (p) (m : p ∈ S) : (2:ℚ) < comp n p := by
    exact_mod_cast (component_data h.2.ne' (subS m)).1
  have tp (p) (m : p ∈ S) : 0 < t p := by
    have z := pos p m
    exact lt_of_lt_of_le (show 0 < reserve (comp n p) by dsimp only [reserve]; apply div_pos <;> linarith) (potential_ge ..)
  have t1 (p) (m : p ∈ S) : t p ≤ 1 :=
    potential_le_one _ _ (component_data h.2.ne' (subS m)).1
  have dp (p) (m : p ∈ S) : 0 ≤ d p := by
    exact mul_nonneg (by dsimp only [w,unitWeight]; positivity) (tp p m).le
  have less (p) (m : p ∈ G) : t (f p) ≤ d p := by
    have om := subS (Finset.mem_filter.mp m).1
    have fm := subS (mem p m)
    exact edge_gain (Finset.mem_image_of_mem _ om) (component_data h.2.ne' om).1
      (component_data h.2.ne' fm).1 (le p m) (component_data h.2.ne' om).2
  have sub : G.image f ⊆ S := by
    intro q qm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp qm; exact mem p pm
  have bound : (∏p∈S,t p) ≤ ∏p∈G,d p := calc
    _ ≤ ∏p∈G.image f,t p := Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p m => (tp p m).le) (fun p m _ => t1 p m)
    _ = ∏p∈G,t (f p) := Finset.prod_image inj
    _ ≤ _ := Finset.prod_le_prod (fun p m => (tp _ (mem p m)).le) less
  have all : (∏p∈D,d p)*(∏p∈G,d p) = (∏p∈S,w p)*(∏p∈S,t p) := calc
    _ = ∏p∈S,d p := Finset.prod_filter_mul_prod_filter_not .. 
    _ = _ := by rw [← Finset.prod_mul_distrib]
  exact le_of_mul_le_mul_right (a:=(∏p∈S,t p))
    ((mul_le_mul_of_nonneg_left bound (Finset.prod_nonneg (fun p m => dp p (Finset.mem_filter.mp m).1))).trans_eq all)
    (Finset.prod_pos tp)

private theorem product_on_uncovered_rows {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (D₀ : Finset ℕ) (cover : ∀ p∈oddBases n, p∉D₀ →
      ∃ q∈oddBases n, comp n q ∣ halfRow n p) (X : ℕ) :
    let S := (oddBases n).filter (fun p => comp n p ≤ X)
    (∏ p ∈ S.filter (fun p => p ∈ D₀), (unitWeight (comp n p) * potential n (comp n p))) ≤
      ∏ p ∈ S, unitWeight (comp n p) := by
  classical
  let S := (oddBases n).filter (fun p => comp n p ≤ X)
  apply product_on_closed_rows h S D₀ (Finset.filter_subset ..)
  intro p sm clean
  obtain ⟨om,small⟩ := Finset.mem_filter.mp sm
  obtain ⟨q,qm,le⟩ := cover p om clean
  have := (component_data h.2.ne' om).1
  have sz : halfRow n p ≤ comp n p := by dsimp only [halfRow]; omega
  exact ⟨q,Finset.mem_filter.mpr ⟨qm,(Nat.le_of_dvd (by have := half_pos h.2.ne' om; omega) le).trans (sz.trans small)⟩,le⟩

/-- At every component cutoff the product of inverse abundancies is bounded
below by the product of endpoint weights on shared rows. The endpoint weight
is at least (x-1)/(x+1), with improvements at 3 and 5 when 3 is a full component. -/
theorem shared_product_at_cutoff {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1 < (oddBases n).card) (X : ℕ) :
    let S := (oddBases n).filter (fun p => comp n p ≤ X)
    (∏ p ∈ S.filter (fun p => p ∈ sharedRows n), (unitWeight (comp n p) * potential n (comp n p))) ≤
      ∏ p ∈ S, unitWeight (comp n p) := by
  apply product_on_uncovered_rows h (sharedRows n) _ X
  intro p pm miss
  obtain ⟨q,qm,_,full⟩ := one_child h many pm miss
  exact ⟨q,qm,full⟩

private lemma product_loss (S : Finset ℕ) (c : ℕ → ℕ) (pos : ∀ p∈S, 2 < c p) :
    1-2*(∑p∈S,1/((c p:ℚ)+1)) ≤ ∏p∈S,endpointWeight (c p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S miss ih =>
    rw [Finset.sum_insert miss,Finset.prod_insert miss]
    have z : (2:ℚ) < c p := by exact_mod_cast pos p (Finset.mem_insert_self ..)
    have non : 0 ≤ endpointWeight (c p) := by
      dsimp [endpointWeight]; apply div_nonneg <;> linarith
    have est := mul_le_mul_of_nonneg_left (ih (fun q m => pos q (Finset.mem_insert_of_mem m))) non
    have eq : endpointWeight (c p)=1-2/((c p:ℚ)+1) := by
      dsimp [endpointWeight]; field_simp; ring
    have nn : 0 ≤ (∑q∈S,1/((c q:ℚ)+1)) := Finset.sum_nonneg (fun _ _ => by positivity)
    have pw : 0 ≤ (1/((c p:ℚ)+1))*(∑q∈S,1/((c q:ℚ)+1)) := mul_nonneg (by positivity) nn
    apply le_trans _ est
    rw [eq]
    rw [show 2/((c p:ℚ)+1)=2*(1/((c p:ℚ)+1)) by ring]
    nlinarith only [pw]

private lemma control_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (m : 3 ∈ oddBases n) :
    (9:ℚ)/16 ≤ unitWeight (comp n 3)*potential n (comp n 3) := by
  let x := comp n 3
  have big : 2 < x := (component_data h.2.ne' m).1
  have odd := Nat.odd_iff.mp (component_data h.2.ne' m).2
  change (9:ℚ)/16 ≤ unitWeight x * potential n x
  by_cases eq : x=3
  · have mem : 3 ∈ components n := eq ▸ Finset.mem_image_of_mem (comp n) m
    rw [eq]; norm_num [unitWeight,potential,mem]
  · have xl : 5 ≤ x := by change x % 2 = 1 at odd; omega
    have xr : (5:ℚ) ≤ x := by exact_mod_cast xl
    have z : (9:ℚ)/16 ≤ endpointWeight x := by
      dsimp [endpointWeight]
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    apply z.trans
    calc endpointWeight x = unitWeight x * reserve x := by
           dsimp [unitWeight,reserve,endpointWeight]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (potential_ge n x) (by unfold unitWeight; positivity)

private lemma factor_three_of_cover {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (D : Finset ℕ) (sub : D ⊆ oddBases n)
    (cover : ∀ p∈oddBases n, p∉D → ∃ q∈oddBases n, comp n q ∣ halfRow n p) :
    (9:ℚ)/16*(∏p∈D.erase 3,endpointWeight (comp n p)) ≤
      ∏x∈components n,unitWeight x := by
  classical
  let P := oddBases n
  let w := fun p => unitWeight (comp n p)*potential n (comp n p)
  let d := fun p => endpointWeight (comp n p)
  have all := product_on_uncovered_rows h D cover n
  have cut : P.filter (fun p => comp n p ≤ n)=P :=
    Finset.filter_true_of_mem fun p _ => Nat.le_of_dvd h.2 (Nat.ordProj_dvd n p)
  change (∏ p ∈ (P.filter (fun p => comp n p ≤ n)).filter (fun p => p ∈ D), w p) ≤
    ∏p∈P.filter (fun p => comp n p ≤ n),unitWeight (comp n p) at all
  have inter : P.filter (fun p => p ∈ D)=D :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
  rw [cut,inter] at all
  have inj := (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n).mono (show (↑P : Set ℕ) ⊆ ↑n.primeFactors from Finset.erase_subset _ _)
  rw [show (∏x∈components n,unitWeight x)=∏p∈P,unitWeight (comp n p) from Finset.prod_image inj]
  apply le_trans _ all
  have pos (p) (m : p ∈ D) : (2:ℚ) < comp n p := by
    exact_mod_cast (component_data h.2.ne' (sub m)).1
  have dn (p) (m : p∈D) : 0 ≤ d p := by
    have z := pos p m; dsimp only [d,endpointWeight]; exact div_nonneg (by linarith) (by linarith)
  have le (p) (m : p∈D) : d p ≤ w p := by
    have z := pos p m
    change endpointWeight (comp n p) ≤ unitWeight (comp n p)*potential n (comp n p)
    calc _ = unitWeight (comp n p)*reserve (comp n p) := by dsimp [unitWeight,reserve,endpointWeight]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (potential_ge ..) (by dsimp [unitWeight]; positivity)
  change (9:ℚ)/16*(∏p∈D.erase 3,d p) ≤ ∏p∈D,w p
  by_cases three : 3 ∈ D
  · rw [← Finset.mul_prod_erase D w three]
    exact mul_le_mul (control_three h (sub three))
      (Finset.prod_le_prod (fun p m => dn p (Finset.mem_of_mem_erase m)) (fun p m => le p (Finset.mem_of_mem_erase m)))
      (Finset.prod_nonneg (fun p m => dn p (Finset.mem_of_mem_erase m)))
      ((by norm_num : (0:ℚ) ≤ 9/16).trans (control_three h (sub three)))
  · rw [Finset.erase_eq_of_notMem three]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg dn) (by norm_num)).trans (Finset.prod_le_prod dn le)

private lemma two_odd_components {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2) :
    2 ∈ n.primeFactors ∧ 1 < (oddBases n).card := by
  classical
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.prime_two.dvd_iff_one_le_factorization h.2.ne' |>.mpr (by omega),h.2.ne'⟩
  refine ⟨two,?_⟩
  by_contra! few
  have lim : (components n).card ≤ 1 := Finset.card_image_le.trans few
  have oddlower : (3:ℚ)/4 ≤ ∏x∈components n,unitWeight x := by
    by_cases empty : components n = ∅
    · rw [empty,Finset.prod_empty]; norm_num
    · have ne := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (by omega : (components n).card=1)
      have m : x ∈ components n := eq ▸ Finset.mem_singleton_self _
      obtain ⟨p,pm,px⟩ := Finset.mem_image.mp m
      have big : 2 < x := px ▸ (component_data h.2.ne' pm).1
      have z : (3:ℚ) ≤ x := by exact_mod_cast big
      rw [eq,Finset.prod_singleton]
      dsimp [unitWeight]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have y : 4 ≤ comp n 2 := by simpa [comp] using Nat.pow_le_pow_right (by decide : 0<2) ha
  have yr : (4:ℚ) ≤ comp n 2 := by exact_mod_cast y
  have binary : (4:ℚ)/5 ≤ unitWeight (comp n 2) := by
    dsimp [unitWeight]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have le := mul_le_mul binary oddlower (by norm_num : (0:ℚ)≤3/4) ((by norm_num : (0:ℚ)≤4/5).trans binary)
  rw [odd_component_product h two] at le; norm_num at le

private theorem mass_of_cover {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2)
    (D : Finset ℕ) (sub : D ⊆ oddBases n)
    (cover : ∀ p∈oddBases n, p∉D → ∃ q∈oddBases n, comp n q ∣ halfRow n p) :
    (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈D.erase 3,1/((comp n p:ℚ)+1) := by
  obtain ⟨two,_⟩ := two_odd_components h ha
  have loss := product_loss (D.erase 3) (comp n) (fun p pm =>
    (component_data h.2.ne' (sub (Finset.mem_of_mem_erase pm))).1)
  have bound := (mul_le_mul_of_nonneg_left loss (by norm_num : (0:ℚ)≤9/16)).trans (factor_three_of_cover h D sub cover)
  have eq := odd_component_product h two
  have powpos : (0:ℚ) < (2:ℚ)^n.factorization 2 := by positivity
  have val : (∏x∈components n,unitWeight x) = ((2:ℚ)^n.factorization 2+1)/(2*(2:ℚ)^n.factorization 2) := by
    dsimp only [unitWeight,comp] at eq ⊢
    push_cast at eq
    field_simp at eq ⊢
    linarith
  rw [val] at bound
  have expr : ((2:ℚ)^n.factorization 2+1)/(2*(2:ℚ)^n.factorization 2)
              = (1+1/(2:ℚ)^n.factorization 2)/2 := by field_simp
  rw [expr] at bound
  rw [show 8/(2:ℚ)^n.factorization 2 = 8*(1/(2:ℚ)^n.factorization 2) by ring]
  linarith only [bound]

/-- Shared odd rows outside the base 3 retain a positive, explicit mass
at all binary exponents a ≥ 4. The lower bound approaches 1/18. -/
theorem mass_shared_away_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2 ≤ n.factorization 2) :
    (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈(sharedRows n).erase 3,1/((comp n p:ℚ)+1) := by
  have many := (two_odd_components h ha).2
  apply mass_of_cover h ha (sharedRows n) (Finset.filter_subset ..)
  intro p pm miss
  obtain ⟨q,qm,_,full⟩ := one_child h many pm miss
  exact ⟨q,qm,full⟩

/-- Bases of odd components whose half-shift contains no full odd component of n. -/
private abbrev terminalRows (n : ℕ) : Finset ℕ :=
  (oddBases n).filter fun p => ∀ q∈oddBases n, ¬comp n q ∣ halfRow n p

private lemma terminal_cover (n p : ℕ) (pm : p∈oddBases n) (miss : p∉terminalRows n) :
    ∃ q∈oddBases n, comp n q ∣ halfRow n p := by
  classical
  by_contra! bad
  exact miss (Finset.mem_filter.mpr ⟨pm,bad⟩)

/-- Only terminal rows are needed for the positive mass bound away from 3. -/
theorem terminal_mass_away_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 2≤n.factorization 2) :
    (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈(terminalRows n).erase 3,1/((comp n p:ℚ)+1) :=
  mass_of_cover h ha (terminalRows n) (Finset.filter_subset ..) (terminal_cover n)

/-- When the binary exponent is at least four, rows away from 3 alone
carry at least 1/36 in reciprocal shifted component weight. -/
theorem mass_of_sixteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    (1:ℚ)/36 ≤ ∑p∈(sharedRows n).erase 3,1/((comp n p:ℚ)+1) := by
  have pow : (16:ℚ) ≤ 2^n.factorization 2 := calc
    (16:ℚ) = 2^4 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have lim : (8:ℚ) / 2^n.factorization 2 ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply le_trans _ (mass_shared_away_three h (by omega))
  linarith only [lim]

/-- A full prime power away from 3 witnesses sharing at a scale linear
in the number of shared odd rows away from 3. -/
theorem small_shared_away_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    ∃ p ∈ (sharedRows n).erase 3, comp n p + 1 ≤ 36*((sharedRows n).erase 3).card := by
  classical
  let S := (sharedRows n).erase 3
  change ∃ p ∈ S, comp n p + 1 ≤ 36*S.card
  by_contra! no
  have bound (p) (pm : p ∈ S) : 1/((comp n p:ℚ)+1) ≤ 1/(36*(S.card:ℚ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_of_lt (no p pm)
  have le := Finset.sum_le_sum bound
  have eql : (∑ _p∈S,1/(36*(S.card:ℚ)+1)) = (S.card:ℚ)/(36*(S.card:ℚ)+1) := by simp [div_eq_mul_inv]
  rw [eql] at le
  have lt : (S.card:ℚ)/(36*(S.card:ℚ)+1) < 1/36 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge (mass_of_sixteen h ha)) (le.trans_lt lt)

private abbrev omegaCount := ArithmeticFunction.cardFactors

/-- The total number of prime factors of 2n, counted with multiplicity, in
excess of two for each odd prime divisor of n. -/
private abbrev excess (n : ℕ) : ℕ := omegaCount (2*n) - 2*(oddBases n).card

private lemma omega_prod (S : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ i∈S, f i ≠ 0) :
    omegaCount (∏ i∈S,f i) = ∑ i∈S,omegaCount (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [omegaCount]
  | insert p S miss ih =>
    have pn := nz p (Finset.mem_insert_self ..)
    have sn := fun i m => nz i (Finset.mem_insert_of_mem m)
    rw [Finset.prod_insert miss,Finset.sum_insert miss,ArithmeticFunction.cardFactors_mul pn
      (Finset.prod_ne_zero_iff.mpr sn),ih sn]

private lemma odd_part_omega {n : ℕ} (hn : n ≠ 0) :
    omegaCount (2*n) = 1 + n.factorization 2 + ∑p∈oddBases n,n.factorization p := by
  have prod := omega_prod n.primeFactors (comp n) (fun p m => pow_ne_zero _ (Nat.prime_of_mem_primeFactors m).ne_zero)
  rw [OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn (n:=n)] at prod
  have pw : (∑ p ∈ n.primeFactors,omegaCount (comp n p)) = ∑p∈n.primeFactors,n.factorization p :=
    Finset.sum_congr rfl (fun p m => ArithmeticFunction.cardFactors_apply_prime_pow (Nat.prime_of_mem_primeFactors m))
  rw [ArithmeticFunction.cardFactors_mul (by decide) hn,ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,prod,pw]
  by_cases two : 2 ∈ n.primeFactors
  · have split := Finset.add_sum_erase n.primeFactors (fun p => n.factorization p) two
    dsimp only [oddBases]; omega
  · have nd : ¬2 ∣ n := fun dv => two (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,hn⟩)
    simp [oddBases,Finset.erase_eq_of_notMem two,Nat.factorization_eq_zero_of_not_dvd nd]

private lemma repeated_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((oddBases n).filter (fun p => 2 ≤ n.factorization p)).card ≤ excess n := by
  let P := oddBases n
  have point (p) (pm : p ∈ P) :
      1+(if 2 ≤ n.factorization p then 1 else 0) ≤ n.factorization p := by
    have m := (Finset.mem_erase.mp pm).2
    have := (Nat.prime_of_mem_primeFactors m).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors m)
    split_ifs <;> omega
  have count := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole] at count
  change P.card + (P.filter (fun p => 2 ≤ n.factorization p)).card ≤ ∑p∈P,n.factorization p at count
  have charge : P.card ≤ n.factorization 2+1 := odd_card_bound h
  rw [excess,odd_part_omega h.2.ne']
  apply Nat.le_sub_of_add_le
  change (P.filter (fun p => 2 ≤ n.factorization p)).card + 2*P.card ≤
    1 + n.factorization 2 + ∑p∈P,n.factorization p
  omega

private lemma large_shift_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ((oddBases n).filter (fun p => ¬ (halfRow n p).Prime)).card ≤ excess n := by
  let P := oddBases n
  have point (p) (pm : p ∈ P) :
      2+(if ¬ (halfRow n p).Prime then 1 else 0) ≤ omegaCount (comp n p+1) := by
    have pos := half_pos h.2.ne' pm
    have twice : comp n p+1=2*halfRow n p := by
      have odd := Nat.odd_iff.mp (component_data h.2.ne' pm).2
      dsimp only [halfRow]; omega
    have op : 0 < omegaCount (halfRow n p) := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr pos
    rw [twice,ArithmeticFunction.cardFactors_mul (by decide) (by omega),ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
    by_cases pr : (halfRow n p).Prime
    · simp [pr]
    · have no : omegaCount (halfRow n p) ≠ 1 := fun eq => pr (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp eq)
      simp only [pr,not_false_eq_true,if_true]
      dsimp only [omegaCount] at op no
      omega
  have c := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_boole] at c
  have sub : (∑p∈P,omegaCount (comp n p+1)) ≤ ∑p∈n.primeFactors,omegaCount (comp n p+1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun _ _ _ => Nat.zero_le _)
  have total := omega_prod n.primeFactors (fun p => comp n p+1) (fun p _ => Nat.succ_ne_zero _)
  have bal : (∏p∈n.primeFactors,(comp n p+1))=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  rw [bal] at total
  change (P.filter (fun p => ¬ (halfRow n p).Prime)).card ≤ omegaCount (2*n)-2*P.card
  rw [total]
  apply Nat.le_sub_of_add_le
  change P.card*2 + (P.filter (fun p => ¬ (halfRow n p).Prime)).card ≤ ∑p∈P,omegaCount (comp n p+1) at c
  simpa only [Nat.mul_comm 2, Nat.add_comm _ (P.card * 2)] using c.trans sub

private lemma half_injective {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    Set.InjOn (halfRow n) ↑(oddBases n) := by
  intro p pm q qm eq
  apply OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n (Finset.mem_erase.mp pm).2 (Finset.mem_erase.mp qm).2
  have po := Nat.odd_iff.mp (component_data h.2.ne' pm).2
  have qo := Nat.odd_iff.mp (component_data h.2.ne' qm).2
  dsimp only [halfRow] at eq
  change comp n p = comp n q
  omega

theorem shared_rows_le_excess {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (sharedRows n).card ≤ 2*excess n+1 := by
  classical
  let D := sharedRows n
  let R := (oddBases n).filter (fun p => 2 ≤ n.factorization p)
  let Q := D.filter (fun p => (halfRow n p).Prime)
  have carry : Q.image (halfRow n) ⊆ insert 2 R := by
    intro q qm
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp qm
    obtain ⟨dm,pr⟩ := Finset.mem_filter.mp pm
    obtain ⟨om,fail⟩ := Finset.mem_filter.mp dm
    subst q
    let x := halfRow n p
    by_cases two : x=2
    · exact two ▸ Finset.mem_insert_self .. 
    · have dv : x ∣ n := half_dvd h om
      have extra : x ∣ n/x := by
        by_contra notdiv
        exact fail (pr.coprime_iff_not_dvd.mpr notdiv)
      have sq : x^2 ∣ n := by
        rw [← Nat.mul_div_cancel' dv,pow_two]
        exact Nat.mul_dvd_mul_left _ extra
      have exp := (pr.pow_dvd_iff_le_factorization h.2.ne').mp sq
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨two,Nat.mem_primeFactors.mpr ⟨pr,dv,h.2.ne'⟩⟩,exp⟩)
  have inj := (half_injective h).mono (show (↑Q : Set ℕ) ⊆ ↑(oddBases n) from
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have cq : Q.card ≤ R.card+1 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card carry).trans (Finset.card_insert_le ..)
  have neg : D.filter (fun p => ¬ (halfRow n p).Prime) ⊆
      (oddBases n).filter (fun p => ¬ (halfRow n p).Prime) := by
    intro p m
    obtain ⟨dm,np⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp dm).1,np⟩
  have cn := (Finset.card_le_card neg).trans (large_shift_count h)
  have parts : Q.card+(D.filter (fun p => ¬ (halfRow n p).Prime)).card = D.card :=
    Finset.card_filter_add_card_filter_not .. 
  have rr : R.card ≤ excess n := repeated_count h
  change D.card ≤ _
  omega

/-- Bounded excess Ω(2n)−2ω(odd part of n) alone implies finiteness. -/
theorem finite_of_bounded_excess (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      ArithmeticFunction.cardFactors (2*n) - 2*(n.primeFactors.erase 2).card ≤ k}.Finite := by
  apply (finite_of_shared_rows (2*k+1)).subset
  rintro n ⟨h,hk⟩
  change excess n ≤ k at hk
  exact ⟨h,(shared_rows_le_excess h).trans (by omega)⟩


private lemma prod_block_bounds (L : List Block) (g : ∀ w∈L,w.Good) :
    0 < (L.map Block.weight).prod ∧ (L.map Block.weight).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons w l ih =>
    have hw := g w (by simp)
    obtain ⟨lp,l1⟩ := ih (fun y m => g y (by simp [m]))
    exact ⟨mul_pos (weight_pos hw) lp,(mul_le_mul_of_nonneg_left l1 (weight_pos hw).le).trans
      (by simpa using (weight_lt hw).le)⟩

private lemma block_fraction (L : List Block) :
    (L.map Block.weight).prod = (((L.map Block.v).prod:ℕ):ℚ)/((L.map Block.u).prod:ℕ) := by
  induction L with
  | nil => norm_num
  | cons x L ih => simp only [List.map_cons,List.prod_cons,Nat.cast_mul,ih,Block.weight]; ring

private lemma denominator_bounds (L : List Block) (R : ℕ)
    (g : ∀w∈L,w.Good) (small : ∀w∈L,w.base≤R) :
    0 < (L.map Block.u).prod ∧ (L.map Block.u).prod ≤ (cap R)^L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have gx := g x (by simp)
    obtain ⟨lp,lq⟩ := ih (fun y m => g y (by simp [m])) (fun y m => small y (by simp [m]))
    have xs := small x (by simp)
    have cx : x.u ≤ cap R := gx.2.2.1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) xs) (by omega))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    exact ⟨Nat.mul_pos (gx.1.trans gx.2.1) lp, (Nat.mul_le_mul cx lq).trans_eq (Nat.mul_comm ..)⟩

/-- Products of boundedly many chain weights have a gap immediately above 1/2.
A block of large base has small loss. For the other blocks the denominators
are bounded and rational separation applies. -/
private lemma chain_gap (k : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ L : List Block,
    L.length ≤ k → (∀w∈L,w.Good) → 1/2 < (L.map Block.weight).prod →
    1/2+δ ≤ (L.map Block.weight).prod := by
  induction k with
  | zero =>
    refine ⟨1/2,by norm_num,?_⟩
    intro L size _ _
    have nil := List.length_eq_zero_iff.mp (by omega : L.length=0)
    subst L; norm_num
  | succ k ih =>
    obtain ⟨δ,dp,ind⟩ := ih
    obtain ⟨R,Rb⟩ := exists_nat_gt (4/δ)
    let M := (cap R)^(k+1)
    have cp : 0 < cap R := by unfold cap; positivity
    have mp : 0 < M := pow_pos cp _
    refine ⟨min (δ/2) (1/(2*M)),lt_min (by positivity) (by positivity),?_⟩
    intro L card g low
    by_cases big : ∃w∈L,R<w.base
    · obtain ⟨x,xm,xb⟩ := big
      have gx := g x xm
      let V := ((L.erase x).map Block.weight).prod
      have eq : (L.map Block.weight).prod=x.weight*V :=
        ((List.perm_cons_erase xm).map Block.weight).prod_eq
      have gr := fun y (m : y ∈ L.erase x) => g y (List.mem_of_mem_erase m)
      obtain ⟨vp,vu⟩ := prod_block_bounds (L.erase x) gr
      change 0<V at vp; change V≤1 at vu
      have sep := ind (L.erase x) (by rw [List.length_erase_of_mem xm]; omega) gr
        ((eq ▸ low).trans_le ((mul_le_mul_of_nonneg_right (weight_lt gx).le vp.le).trans_eq (one_mul V)))
      change 1/2+δ≤V at sep
      have loss := weighted_loss [x] R (by simpa using gx) (by simpa using xb.le)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.cast_one] at loss
      have xr : (4:ℚ)<R*δ := (div_lt_iff₀ dp).mp Rb
      have rp : (0:ℚ)<R := lt_trans (by positivity) Rb
      have small : 1-x.weight ≤ δ/2 := by
        apply le_of_mul_le_mul_left (a:=(R:ℚ)) _ rp
        linarith only [loss,xr]
      have smallV := mul_le_mul_of_nonneg_left vu (sub_nonneg.mpr (weight_lt gx).le)
      rw [eq]
      nlinarith only [small,smallV,sep,min_le_left (δ/2) (1/(2*(M:ℚ)))]
    · push Not at big
      obtain ⟨bp,bm⟩ := denominator_bounds L R g big
      let B := (L.map Block.u).prod
      let A := (L.map Block.v).prod
      have bm' : B≤M := bm.trans (Nat.pow_le_pow_right cp card)
      have pos : (0:ℚ)<B := by exact_mod_cast bp
      have eq : (L.map Block.weight).prod=(A:ℚ)/B := block_fraction L
      rw [eq] at low ⊢
      have gt := (lt_div_iff₀ pos).mp low
      have ng : B<2*A := by exact_mod_cast (show (B:ℚ)<2*A by linarith)
      have unit : (B:ℚ)+1≤2*A := by exact_mod_cast ng
      have scale : 1/(2*(M:ℚ))≤1/(2*(B:ℚ)) := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 bm')
      apply (add_le_add le_rfl ((min_le_right _ _).trans scale)).trans
      apply (le_div_iff₀ pos).mpr
      have cancel : (1/(2*(B:ℚ)))*(B:ℚ)=1/2 := by field_simp
      nlinarith only [unit,cancel]

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1-(∑ p∈S,1/((w p:ℚ)+1)) ≤ ∏ p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np,Finset.prod_insert np]
    let s := ∑q∈S,1/((w q:ℚ)+1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w p:ℚ)/((w p:ℚ)+1))
    have r : (w p:ℚ)/((w p:ℚ)+1)=1-1/((w p:ℚ)+1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1-(1/((w p:ℚ)+1)+s)≤_
    nlinarith [mul_nonneg nn (by positivity : 0≤1/((w p:ℚ)+1))]

/-- Deleting any bounded number of shared rows leaves a positive reciprocal
mass whenever a shared row remains and the binary exponent is at least two.
The lower bound depends only on the number deleted, even if their bases and
their exponents vary with the solution. -/
theorem mass_after_deleting_shared (k : ℕ) : ∃ δ : ℚ, 0<δ ∧ ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 2≤n.factorization 2 → ∀ E ⊆ sharedRows n,
    (sharedRows n \ E).card ≤ k → E.Nonempty → δ ≤ ∑p∈E,1/((comp n p:ℚ)+1) := by
  classical
  obtain ⟨δ,dp,gap⟩ := chain_gap (2*k+1)
  refine ⟨δ/4,by positivity,?_⟩
  intro n h ha E sub size ne
  obtain ⟨two,many⟩ := two_odd_components h ha
  let T := aboveRows n E
  let P := oddBases n \ T
  have eo : E⊆oddBases n := sub.trans (Finset.filter_subset ..)
  have toP : T⊆oddBases n := fun _ m => (mem_aboveRows.mp m).1
  have et : E ⊆ T := fun p m => mem_aboveRows.mpr ⟨eo m,p,m,.refl⟩
  have po : P⊆oddBases n := Finset.sdiff_subset
  have closed {p q} (pm : p∈P) (e : feeds n q p) : q∈P :=
    Finset.mem_sdiff.mpr ⟨(feeds_data h many e).1,
      fun qt => (Finset.mem_sdiff.mp pm).2 (above_closed qt e)⟩
  have csub : P.filter (fun p => p∈sharedRows n) ⊆ sharedRows n \ E := by
    intro p pm
    obtain ⟨pc,sh⟩ := Finset.mem_filter.mp pm
    exact Finset.mem_sdiff.mpr ⟨sh,fun m => (Finset.mem_sdiff.mp pc).2 (et m)⟩
  have count := (Finset.card_le_card csub).trans size
  have startsBound := core_starts h P po @closed
  let C := P.image (comp n)
  have co : C ⊆ components n := Finset.image_subset_image po
  have cdata (x) (m : x ∈ C) : 2 < x ∧ Odd x := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp (co m)
    exact component_data h.2.ne' pm
  obtain ⟨L,len,good,prod⟩ := chain_partition C cdata (fun _ xm _ ym ne => component_separated (co xm) (co ym) ne)
  let z := single (comp n 2)
  let K := z::L
  let w := fun p => unitWeight (comp n p)
  let V := (K.map Block.weight).prod
  let Y := ∏p∈T,w p
  have kg (x) (m : x∈K) : x.Good := (List.mem_cons.mp m).elim
    (fun eq => eq ▸ single_good (pow_pos (by decide : 0<2) _)) (good x)
  have vp := prod_block_bounds K kg
  change 0<V ∧ V≤1 at vp
  have kl : K.length ≤ 2*k+1 := by
    change L.length+1 ≤ _
    change (starts C).card ≤ _ at startsBound
    omega
  have inj := OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n
  have cv : V = w 2 * ∏p∈P,w p := by
    change z.weight * (L.map Block.weight).prod = _
    rw [prod]
    change z.weight * (∏ x∈P.image (comp n),unitWeight x) = _
    rw [Finset.prod_image (inj.mono (po.trans (Finset.erase_subset ..)))]
    simp [z,single,Block.weight,w,unitWeight]
  have eq : V*Y=1/2 := by
    rw [cv,mul_assoc]
    change w 2*((∏p∈oddBases n\T,w p)*∏p∈T,w p)=_
    rw [Finset.prod_sdiff toP,Finset.mul_prod_erase _ w two]
    exact inverse_product h
  have wp (p) (pm : p∈T) : 0<w p := by
    have z : (2:ℚ)<comp n p := by exact_mod_cast (component_data h.2.ne' (toP pm)).1
    dsimp [w,unitWeight]; exact div_pos (by linarith) (by positivity)
  have small : Y<1 := by
    have ineq := Finset.prod_lt_prod_of_nonempty (s:=T) (f:=w) (g:=fun _ => (1:ℚ))
      wp (fun p _ => (div_lt_one (by positivity : 0<(comp n p:ℚ)+1)).mpr (by linarith)) (ne.mono et)
    simpa only [Finset.prod_const_one,Y] using ineq
  have better := gap K kl kg (show 1/2<V by nlinarith only [eq,mul_pos vp.1 (sub_pos.mpr small)])
  change 1/2+δ ≤ V at better
  let m := ∑ p∈T,1/((comp n p:ℚ)+1)
  have loss : 1-m ≤ Y := inverse_product_loss T (comp n)
  have nn : 0 ≤ m := Finset.sum_nonneg (fun _ _ => by positivity)
  have lower : δ ≤ m := by
    nlinarith only [better,eq,mul_le_mul_of_nonneg_left loss vp.1.le,mul_le_mul_of_nonneg_right vp.2 nn]
  have up : m ≤ ∑p∈T,1/((comp n p:ℚ)-1) := by
    apply Finset.sum_le_sum
    intro p pm
    have z : (2:ℚ)<comp n p := by exact_mod_cast (component_data h.2.ne' (toP pm)).1
    apply one_div_le_one_div_of_le <;> linarith
  have sh (p) (pm : p∈E) : 1/((comp n p:ℚ)-1) ≤ 2*(1/((comp n p:ℚ)+1)) := by
    have z : (3:ℚ)≤comp n p := by exact_mod_cast (component_data h.2.ne' (eo pm)).1
    rw [mul_one_div]; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; linarith
  have sum := Finset.sum_le_sum sh
  rw [←Finset.mul_sum] at sum
  have val := (lower.trans up).trans (above_mass h many E eo)
  linarith only [val,sum]

/-- The reciprocal mass of any collection of primes in one dyadic band.
This uses the elementary primorial bound from the central binomial coefficient. -/
private theorem dyadic_mass (S : Finset ℕ) {j : ℕ} (hj : 0<j)
    (hp : ∀ p ∈ S, p.Prime) (band : ∀ p ∈ S, 2^j≤p ∧ p<2^(j+1)) :
    (∑ p ∈ S, (1:ℚ)/p) ≤ 4/(j:ℚ) := by
  classical
  let X := 2^(j+1)
  have sub : S ⊆ (Finset.range (X+1)).filter Nat.Prime := by
    intro p sp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (band p sp).2),hp p sp⟩
  have bound : 2^(j*S.card) ≤ 2^(4*2^j) := calc
    _ = ∏ p ∈ S, 2^j := by simp [pow_mul]
    _ ≤ ∏ p ∈ S,p := Finset.prod_le_prod' (fun p sp => (band p sp).1)
    _ ≤ primorial X := Finset.prod_le_prod_of_subset_of_one_le' sub
      (fun p h _ => (Finset.mem_filter.mp h).2.one_lt.le)
    _ ≤ 4^X := primorial_le_four_pow X
    _ = _ := by dsimp [X]; rw [show (4:ℕ)=2^2 by decide,←pow_mul,pow_succ]; congr 1; ring
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  calc
    _ ≤ ∑ _p ∈ S, (1:ℚ)/(2:ℚ)^j := Finset.sum_le_sum (fun p sp =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band p sp).1))
    _ = (S.card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hj)).mpr
      rw [mul_comm (S.card:ℚ)]
      exact_mod_cast c

/-- The dyadic bound above is from PR 67518. The order facts below also appear in PR 100548. -/
private noncomputable abbrev ordTwo (p : ℕ) := orderOf (2 : ZMod p)
private lemma ord_facts {p : ℕ} (pr : p.Prime) (p2 : p≠2) :
    0 < ordTwo p ∧ ordTwo p ∣ p-1 ∧ ∀m, ordTwo p ∣ m → p ∣ 2^m-1 := by
  have : Fact p.Prime := ⟨pr⟩
  have nz : (2:ZMod p)≠0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have d := ZMod.orderOf_dvd_card_sub_one nz
  refine ⟨Nat.pos_of_dvd_of_pos d (Nat.sub_pos_of_lt pr.one_lt),d,?_⟩
  intro m hm
  have e := orderOf_dvd_iff_pow_eq_one.mp hm
  have c : (2^m:ℕ) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using e)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n:=m))).mp c.symm

/-- A set of primes having one order j has weight at most 1/t once
j ≥ 2^t. Their product divides 2^j−1 and each prime exceeds j. -/
private lemma order_class_mass (S : Finset ℕ) {t j : ℕ} (tp : 0<t) (bound : 2^t≤j)
    (data : ∀p∈S,p.Prime ∧ p≠2 ∧ ordTwo p=j) :
    (∑p∈S,(1:ℚ)/p) ≤ 1/(t:ℚ) := by
  have jp : 0<j := (pow_pos (by decide : 0<2) t).trans_le bound
  have mp : 0<2^j-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have large (p) (m : p∈S) : j≤p := by
    obtain ⟨pr,p2,ord⟩ := data p m
    have dvd := (ord_facts pr p2).2.1
    rw [ord] at dvd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) dvd
    omega
  have dvd := Finset.prod_primes_dvd (2^j-1) (s:=S) (fun p m => (data p m).1.prime)
    (fun p m => (ord_facts (data p m).1 (data p m).2.1).2.2 j ((data p m).2.2 ▸ dvd_refl _))
  have cmp : 2^(t*S.card) ≤ 2^j := calc
    _ = ∏ _p∈S,2^t := by rw [pow_mul,Finset.prod_const]
    _ ≤ ∏ p∈S,p := Finset.prod_le_prod' (fun p m => bound.trans (large p m))
    _ ≤ 2^j-1 := Nat.le_of_dvd mp dvd
    _ ≤ _ := Nat.sub_le _ _
  have cnt := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cmp
  calc
    _ ≤ ∑ _p∈S,(1:ℚ)/j := Finset.sum_le_sum (fun p m =>
      one_div_le_one_div_of_le (by exact_mod_cast jp) (by exact_mod_cast large p m))
    _ = (S.card:ℚ)/j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by exact_mod_cast jp) (by exact_mod_cast tp)).mpr
      rw [one_mul,mul_comm]; exact_mod_cast cnt

private abbrev labels (j p : ℕ) : Prop := Nat.log2 p=j ∨ ordTwo p=j

private lemma label_bound {j p : ℕ} (pr : p.Prime) (p2 : p≠2) (m : labels j p) :
    p ≤ 2^(j+1) := by
  rcases m with eq|eq
  · exact (eq ▸ Nat.lt_log2_self).le
  · have dvd := (ord_facts pr p2).2.2 j (eq ▸ dvd_refl _)
    have pos := eq ▸ (ord_facts pr p2).1
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : j≠0))) dvd
    have inc := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ j)
    omega

private lemma label_light {η : ℚ} (hp : 0<η) : ∃D : ℕ, ∀{j : ℕ}, D≤j →
    ∀S : Finset ℕ, (∀p∈S,p.Prime ∧ p≠2 ∧ labels j p) → (∑p∈S,(1:ℚ)/p) ≤ η := by
  classical
  obtain ⟨t,tb⟩ := exists_nat_gt (5/η)
  have tpq : (0:ℚ)<t := lt_trans (by positivity : (0:ℚ)<5/η) tb
  have tp : 0<t := by exact_mod_cast tpq
  refine ⟨2^t,?_⟩
  intro j large S data
  let B := S.filter (fun p => p.log2=j)
  let O := S.filter (fun p => ¬p.log2=j)
  have tj : t≤j := (Nat.lt_two_pow_self.le).trans large
  have jp := tp.trans_le tj
  have band := dyadic_mass B jp (fun p m => (data p (Finset.mem_filter.mp m).1).1)
    (fun p m => by
      obtain ⟨pm,eq⟩ := Finset.mem_filter.mp m
      rw [←eq]
      exact ⟨(Nat.le_log2 (data p pm).1.ne_zero).mp le_rfl,Nat.lt_log2_self⟩)
  have ord := order_class_mass O tp large (fun p m => by
    obtain ⟨pm,ne⟩ := Finset.mem_filter.mp m
    obtain ⟨pr,p2,l⟩ := data p pm
    exact ⟨pr,p2,l.resolve_left ne⟩)
  have parts := Finset.sum_filter_add_sum_filter_not S (fun p => p.log2=j) (fun p => (1:ℚ)/p)
  have cmp : (4:ℚ)/j ≤ 4/t := div_le_div_of_nonneg_left (by norm_num) tpq (by exact_mod_cast tj)
  have small : (5:ℚ)/t ≤ η := (div_le_iff₀ tpq).mpr (by linarith only [(div_lt_iff₀ hp).mp tb])
  change (∑p∈B,(1:ℚ)/p)+(∑p∈O,(1:ℚ)/p)=_ at parts
  rw [←parts]
  exact (add_le_add (band.trans cmp) ord).trans (by linarith only [small,show (4:ℚ)/t+1/t=5/t by ring])

private lemma small_shared_bound (L : ℕ) : ∃V : ℕ, ∀{n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀p∈sharedRows n,p≤L) → n≤V := by
  obtain ⟨V,cap⟩ := (finite_of_shared_rows (L+1)).bddAbove
  refine ⟨V,?_⟩
  intro n h small
  have sg : sharedRows n ⊆ Finset.range (L+1) := fun p pm => Finset.mem_range.mpr (by have := small p pm; omega)
  exact cap (show n∈{m : ℕ | Erdos1052.IsUnitaryPerfect m ∧ (sharedRows m).card≤L+1} from
      ⟨h,by simpa using Finset.card_le_card sg⟩)

private lemma high_label_bound (k L : ℕ) : ∃ (ε : ℚ) (D V : ℕ), 0<ε ∧ ∀{n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 2≤n.factorization 2 → ∀A X : Finset ℕ,
    A.card≤k → (∀j∈A,D≤j) → (∑p∈X,1/((comp n p:ℚ)+1))≤ε →
    (∀p∈sharedRows n,p∈X ∨ p≤L ∨ ∃j∈A,labels j p) → n≤V := by
  classical
  obtain ⟨δ,dp,gap⟩ := mass_after_deleting_shared (L+1)
  let η : ℚ := δ/(k+2)
  have ep : 0<η := div_pos dp (by positivity)
  obtain ⟨D,light⟩ := label_light ep
  obtain ⟨V,base⟩ := small_shared_bound L
  refine ⟨η,D,V,ep,?_⟩
  intro n h ha A X ac little exc cov
  have pr {p} (m : p∈sharedRows n) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
  have p2 {p} (m : p∈sharedRows n) := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).1
  by_cases small : ∀p∈sharedRows n,p≤L
  · exact base h small
  · push Not at small
    let E := (sharedRows n).filter (fun p => L<p)
    have sub : E ⊆ sharedRows n := Finset.filter_subset .. 
    have es : E.Nonempty := by obtain ⟨p,pm,lo⟩ := small; exact ⟨p,Finset.mem_filter.mpr ⟨pm,lo⟩⟩
    have sm : sharedRows n \ E ⊆ Finset.range (L+1) := by
      intro p pm
      obtain ⟨inB,out⟩ := Finset.mem_sdiff.mp pm
      have le : p≤L := le_of_not_gt (fun lt => out (Finset.mem_filter.mpr ⟨inB,lt⟩))
      exact Finset.mem_range.mpr (by omega)
    have lower := gap h ha E sub (by simpa using Finset.card_le_card sm) es
    have exists_label (p) (pm : p∈E\X) : ∃j∈A,labels j p :=
      ((cov p (sub (Finset.mem_sdiff.mp pm).1)).resolve_left (Finset.mem_sdiff.mp pm).2).resolve_left
        (not_le_of_gt (Finset.mem_filter.mp (Finset.mem_sdiff.mp pm).1).2)
    choose! f mem fit using exists_label
    have row (j) (jm : j∈A) : (∑p∈(E\X).filter (fun p => f p=j),(1:ℚ)/p)≤η := by
      apply light (little j jm)
      intro p pm
      obtain ⟨em,eq⟩ := Finset.mem_filter.mp pm
      exact ⟨pr (sub (Finset.mem_sdiff.mp em).1),p2 (sub (Finset.mem_sdiff.mp em).1),eq ▸ fit p em⟩
    have total := Finset.sum_le_sum row
    rw [Finset.sum_fiberwise_of_maps_to mem] at total
    have est := Finset.sum_le_sum (s:=E\X) (f:=fun p => 1/((comp n p:ℚ)+1)) (g:=fun p => (1:ℚ)/p) (fun p pm => by
      have om := (Finset.mem_filter.mp (sub (Finset.mem_sdiff.mp pm).1)).1
      have prime := pr (sub (Finset.mem_sdiff.mp pm).1)
      have exp := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp om).2)
      have pw : p≤comp n p := by simpa only [comp,pow_one] using Nat.pow_le_pow_right prime.pos (show 1≤n.factorization p by omega)
      apply one_div_le_one_div_of_le (by exact_mod_cast prime.pos)
      exact_mod_cast (show p≤comp n p+1 by omega))
    let w := fun p => 1/((comp n p:ℚ)+1)
    have subX : E∩X ⊆ X := Finset.inter_subset_right
    have rest := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) subX (fun _ _ _ => by dsimp [w]; positivity)
    have parts := Finset.sum_inter_add_sum_sdiff E X w
    change (∑p∈E,w p) ≥ δ at lower
    change (∑p∈X,w p) ≤ η at exc
    have cmp := est.trans total
    change (∑p∈E\X,w p) ≤ _ at cmp
    simp only [Finset.sum_const,nsmul_eq_mul] at cmp
    have card : (A.card:ℚ) ≤ k := by exact_mod_cast ac
    have up := mul_le_mul_of_nonneg_right card ep.le
    have eq : ((k:ℚ)+2)*η=δ := by dsimp [η]; field_simp
    exfalso
    nlinarith only [lower,rest,parts,exc,cmp,up,eq,ep]

private lemma bounded_shared_cover (k L : ℕ) : ∃ (ε : ℚ) (U : ℕ), 0<ε ∧ ∀{n : ℕ},
    Erdos1052.IsUnitaryPerfect n → 2≤n.factorization 2 → ∀ A X : Finset ℕ, A.card≤k →
    (∑p∈X,1/((comp n p:ℚ)+1))≤ε →
    (∀p∈sharedRows n,p∈X ∨ p≤L ∨ ∃j∈A,labels j p) → n≤U := by
  classical
  induction k generalizing L with
  | zero =>
    obtain ⟨ε,D,U,ep,cap⟩ := high_label_bound 0 L
    refine ⟨ε,U,ep,fun h ha A X ac => cap h ha A X ac ?_⟩
    have nil := Finset.card_eq_zero.mp (by omega : A.card=0)
    simp [nil]
  | succ k ih =>
    obtain ⟨ε,D,V,ep,big⟩ := high_label_bound (k+1) L
    let L' := max L (2^(D+1))
    obtain ⟨η,U,hp,ind⟩ := ih L'
    refine ⟨min ε η,max V U,lt_min ep hp,?_⟩
    intro n h ha A X ac exc cov
    have pr {p} (m : p∈sharedRows n) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).2
    have p2 {p} (m : p∈sharedRows n) := (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).1
    by_cases little : ∃j∈A,j<D
    · obtain ⟨j,jm,jd⟩ := little
      apply le_trans _ (le_max_right ..)
      apply ind h ha (A.erase j) X (by have := Finset.card_erase_add_one jm; omega) (exc.trans (min_le_right ..))
      intro p pm
      rcases cov p pm with miss|low|⟨c,cm,pc⟩
      · exact Or.inl miss
      · exact Or.inr (Or.inl (low.trans (le_max_left ..)))
      · apply Or.inr
        by_cases eq : c=j
        · subst c
          exact Or.inl ((label_bound (pr pm) (p2 pm) pc).trans ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1≤D+1)).trans (le_max_right ..)))
        · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨eq,cm⟩,pc⟩
    · push Not at little
      exact (big h ha A X ac little (exc.trans (min_le_left ..)) cov).trans (le_max_left ..)

/-- After any bounded number of chosen dyadic intervals and order classes,
all sufficiently large solutions retain uniformly positive reciprocal mass
in the shared rows outside the chosen classes. -/
theorem shared_mass_outside_labels (k : ℕ) : ∃ (ε : ℚ) (U : ℕ), 0<ε ∧ ∀{n : ℕ},
    Erdos1052.IsUnitaryPerfect n → U<n → ∀ A : Finset ℕ, A.card≤k →
    ε < ∑p∈(sharedRows n).filter (fun p => p.log2∉A ∧ orderOf (2:ZMod p)∉A),1/((comp n p:ℚ)+1) := by
  classical
  obtain ⟨ε,U,ep,cap⟩ := bounded_shared_cover k 0
  obtain ⟨V,low⟩ := (finite_of_shared_rows 2).bddAbove
  refine ⟨ε,max U V,ep,?_⟩
  intro n h large A ac
  by_cases hi : 2≤n.factorization 2
  · by_contra! exc
    let X := (sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A)
    have cover (p) (pm : p∈sharedRows n) : p∈X ∨ p≤0 ∨ ∃j∈A,labels j p := by
      by_cases b : p.log2∈A
      · exact Or.inr (Or.inr ⟨_,b,Or.inl rfl⟩)
      by_cases o : ordTwo p∈A
      · exact Or.inr (Or.inr ⟨_,o,Or.inr rfl⟩)
      exact Or.inl (Finset.mem_filter.mpr ⟨pm,b,o⟩)
    exact (not_le_of_gt ((le_max_left ..).trans_lt large)) (cap h hi A X ac exc cover)
  · have size : (sharedRows n).card≤(oddBases n).card := Finset.card_le_card (Finset.filter_subset ..)
    have lim := odd_card_bound h
    have sm := low (show n∈{m : ℕ | Erdos1052.IsUnitaryPerfect m ∧ (sharedRows m).card≤2} from ⟨h,by omega⟩)
    omega

/-- The overlapping odd prime bases alone must escape every fixed finite
number of dyadic intervals and multiplicative-order classes, even when the
two kinds of sets are freely combined and their indices vary with n. -/
theorem finite_of_shared_mixed_cover (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃A : Finset ℕ, A.card≤k ∧
      ∀p∈(n.primeFactors.erase 2).filter (fun p => let v := (p^n.factorization p+1)/2
                                            ¬v.Coprime (n/v)),
        p.log2∈A ∨ orderOf (2:ZMod p)∈A}.Finite := by
  classical
  obtain ⟨ε,U,ep,main⟩ := shared_mass_outside_labels k
  apply (Set.finite_Iic U).subset
  rintro n ⟨h,A,ac,cover⟩
  change n≤U
  by_contra! big
  have eq : (sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p pm miss
    exact (cover p pm).elim miss.1 miss.2
  have low := main h big A ac
  change ε < ∑p∈(sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A),_ at low
  rw [eq,Finset.sum_empty] at low
  linarith

/-- A uniform bound on dyadic bands occupied by overlapping odd primes
alone is equivalent to the unrestricted conjecture. -/
theorem finite_iff_shared_dyadic_bands :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔ ∃k : ℕ, ∀n,
      Erdos1052.IsUnitaryPerfect n → ((sharedRows n).image Nat.log2).card≤k := by
  constructor
  · intro fin
    obtain ⟨k,b⟩ := (fin.image (fun n => ((sharedRows n).image Nat.log2).card)).bddAbove
    exact ⟨k,fun n h => b ⟨n,h,rfl⟩⟩
  · rintro ⟨k,b⟩
    exact (finite_of_shared_mixed_cover k).subset (fun n h =>
      ⟨h,_,b n h,fun _ m => Or.inl (Finset.mem_image_of_mem Nat.log2 m)⟩)

/-- Seed order description from PR 67518. -/
private lemma seed_order_index {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (ha : 0<a)
    (dv : p∣2^a+1) :
    (∃ c∈(ordCompl[2] a).divisors, ordTwo p=2*a/c) ∧
      2^(a.factorization 2+1)∣ordTwo p := by
  let r := ordTwo p
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left z
  have nn : (-1:ZMod p)≠1 := by
    intro eq
    have zero : (2:ZMod p)=0 := by linear_combination -eq
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have dr : r∣2*a := orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm,pow_mul,neg]; norm_num)
  have no : ¬r∣a := fun e => nn (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp e))
  obtain ⟨c,eq⟩ := dr
  have cp : 0<c := by by_contra! hc; have zero : c=0 := Nat.eq_zero_of_le_zero hc; simp [zero] at eq; omega
  have odd : ¬2∣c := by
    rintro ⟨j,hj⟩
    apply no
    exact ⟨j,by rw [hj] at eq; nlinarith only [eq]⟩
  have co := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have cd : c∣a := co.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left c r)
  have cm := Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd cd odd,(Nat.ordCompl_pos _ ha.ne').ne'⟩
  have binary : 2^(a.factorization 2+1)∣2*a := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd a 2)
  refine ⟨⟨c,cm,by change r=2*a/c; rw [eq,Nat.mul_div_cancel _ cp]⟩,?_⟩
  exact (co.pow_left _).dvd_of_dvd_mul_right (eq ▸ binary)

/-- Seed primes can be covered by one order class per odd divisor of the
binary exponent. Only exterior overlapping primes need dyadic intervals. -/
theorem finite_of_seed_divisors_and_external_shared_bands (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
      (ordCompl[2] (n.factorization 2)).divisors.card+
        (((sharedRows n).filter (fun p => ¬p∣2^n.factorization 2+1)).image Nat.log2).card≤k}.Finite := by
  classical
  apply (finite_of_shared_mixed_cover k).subset
  rintro n ⟨h,size⟩
  let a := n.factorization 2
  let D := (ordCompl[2] a).divisors
  let O := ((sharedRows n).filter (fun p => ¬p∣2^a+1)).image Nat.log2
  let I := D.image (fun c => 2*a/c)
  refine ⟨h,I∪O,(Finset.card_union_le ..).trans ((Nat.add_le_add_right Finset.card_image_le _).trans size),?_⟩
  intro p pm
  have om := (Finset.mem_filter.mp pm).1
  have pp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp om).2
  have p2 := (Finset.mem_erase.mp om).1
  by_cases dv : p∣2^a+1
  · have ap : 0<a := by
      by_contra! small
      have eq : a=0 := by omega
      rw [eq] at dv
      exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (by simpa using dv))
    obtain ⟨c,cm,eq⟩ := (seed_order_index pp p2 ap dv).1
    exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,cm,eq.symm⟩))
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨pm,dv⟩)))

private lemma reciprocal_initial (j : ℕ) : ∀S : Finset ℕ, (∀ y∈S,0<y ∧ y<2^j) →
    (∑y∈S,(1:ℚ)/y) ≤ j := by
  classical
  induction j with
  | zero =>
    intro S data
    have nil : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y m => by
      obtain ⟨lo,hi⟩ := data y m; simp only [pow_zero] at hi; omega)
    simp [nil]
  | succ j ih =>
    intro S data
    let L := S.filter (fun y => y<2^j)
    let H := S.filter (fun y => ¬y<2^j)
    have low := ih L (fun y m => ⟨(data y (Finset.mem_filter.mp m).1).1,(Finset.mem_filter.mp m).2⟩)
    have sub : H⊆Finset.Ico (2^j) (2^(j+1)) := fun y m => Finset.mem_Ico.mpr
      ⟨le_of_not_gt (Finset.mem_filter.mp m).2,(data y (Finset.mem_filter.mp m).1).2⟩
    have card := Finset.card_le_card sub
    rw [Nat.card_Ico,pow_succ] at card
    have count : H.card≤2^j := by omega
    have upper : (∑ y∈H,(1:ℚ)/y)≤1 := calc
      _ ≤ ∑ _y∈H,(1:ℚ)/(2:ℚ)^j := Finset.sum_le_sum (fun y m =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp (sub m)).1))
      _ = (H.card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
      _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast count)
    have parts := Finset.sum_filter_add_sum_filter_not S (fun y => y<2^j) (fun y => (1:ℚ)/y)
    change (∑ y∈L,(1:ℚ)/y)+(∑ y∈H,(1:ℚ)/y)=_ at parts
    push_cast; linarith

private lemma reciprocal_by_count (S : Finset ℕ) (M : ℕ) (cnt : S.card≤M)
    (pos : ∀p∈S,0<p) : (∑p∈S,(1:ℚ)/p) ≤ M.log2+2 := by
  classical
  let j := M.log2+1
  let H := S.filter (fun y => ¬y<2^j)
  let L := S.filter (fun y => y<2^j)
  have lt : M<2^j := Nat.lt_log2_self
  have card : H.card≤2^j := ((Finset.card_le_card (Finset.filter_subset ..)).trans cnt).trans lt.le
  have low := reciprocal_initial j L (fun p m => ⟨pos p (Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩)
  have upper : (∑p∈H,(1:ℚ)/p)≤1 := calc
    _ ≤ ∑_p∈H,(1:ℚ)/(2:ℚ)^j := Finset.sum_le_sum (fun p m =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_of_not_gt (Finset.mem_filter.mp m).2))
    _ = (H.card:ℚ)/(2:ℚ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast card)
  have parts := Finset.sum_filter_add_sum_filter_not S (fun y => y<2^j) (fun y => (1:ℚ)/y)
  change (∑p∈L,(1:ℚ)/p)+(∑p∈H,(1:ℚ)/p)=_ at parts
  dsimp only [j] at low; push_cast at low; linarith

/-- The reciprocal contribution of any subset of the binary seed is small
when the power of two dividing a dominates log₂(a+1). -/
private lemma seed_mass_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {a : ℕ} (ap : 0<a) (S : Finset ℕ) (sub : S ⊆ oddBases n)
    (seed : ∀p∈S,p∣2^a+1) :
    (∑p∈S,1/((comp n p:ℚ)+1)) ≤ ((a+1).log2+2)/(2:ℚ)^(a.factorization 2+1) := by
  classical
  let s := 2^(a.factorization 2+1)
  let f := fun p : ℕ => (p-1)/s
  have sp : 0<s := pow_pos (by decide) _
  have pr {p} (m : p∈S) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2
  have p2 {p} (m : p∈S) := (Finset.mem_erase.mp (sub m)).1
  have eq (p) (m : p∈S) : s*f p=p-1 := by
    have sd := (seed_order_index (pr m) (p2 m) ap (seed p m)).2
    exact Nat.mul_div_cancel' (sd.trans (ord_facts (pr m) (p2 m)).2.1)
  have fp (p) (m : p∈S) : 0<f p := by
    have e := eq p m
    have lo := (pr m).one_lt
    by_contra! zero
    have val : f p=0 := by omega
    rw [val,mul_zero] at e; omega
  have inj : Set.InjOn f ↑S := by
    intro p pm q qm same
    have ep := eq p pm; have eq' := eq q qm
    rw [same] at ep
    have := (pr pm).pos; have := (pr qm).pos
    omega
  have embed := Finset.prod_primes_dvd (2^a+1) (s:=S) (fun p m => (pr m).prime) seed
  have bnd : 2^S.card ≤ 2^(a+1) := calc
    _ = ∏_p∈S,2 := by rw [Finset.prod_const]
    _ ≤ ∏p∈S,p := Finset.prod_le_prod' (fun p m => (pr m).two_le)
    _ ≤ 2^a+1 := Nat.le_of_dvd (Nat.succ_pos _) embed
    _ ≤ _ := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=a); omega
  have cnt : (S.image f).card≤a+1 := Finset.card_image_le.trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bnd)
  have harmonic := reciprocal_by_count (S.image f) (a+1) cnt (fun y m => by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp m; exact fp p pm)
  rw [Finset.sum_image inj] at harmonic
  have point (p) (m : p∈S) : (s:ℚ)*(1/((comp n p:ℚ)+1)) ≤ 1/(f p:ℚ) := by
    have e := eq p m
    have whole := (pr m).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2)
    have pw : p≤comp n p := by simpa only [comp,pow_one] using Nat.pow_le_pow_right (pr m).pos (show 1≤n.factorization p by omega)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast fp p m)).mpr
    rw [one_mul]
    exact_mod_cast (show s*f p≤comp n p+1 by omega)
  have total := Finset.sum_le_sum point
  rw [←Finset.mul_sum] at total
  apply (le_div_iff₀ (by positivity)).mpr
  have rat : (s:ℚ)=(2:ℚ)^(a.factorization 2+1) := by simp [s]
  rw [←rat,mul_comm]
  exact total.trans harmonic

/-- Outside both the seed and any bounded number of size or order classes,
the shared mass has an explicit loss term controlled by the binary exponent. -/
theorem external_shared_mass_outside_labels (k : ℕ) : ∃ (ε : ℚ) (U : ℕ), 0<ε ∧ ∀{n : ℕ},
    Erdos1052.IsUnitaryPerfect n → U<n → 0<n.factorization 2 → ∀ A : Finset ℕ, A.card≤k →
    let a := n.factorization 2
    ε - ((a+1).log2+2)/(2:ℚ)^(a.factorization 2+1) <
      ∑p∈(sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A ∧ ¬p∣2^a+1),1/((comp n p:ℚ)+1) := by
  classical
  obtain ⟨ε,U,ep,cap⟩ := shared_mass_outside_labels k
  refine ⟨ε,U,ep,?_⟩
  intro n h large ap A ac a
  let T := (sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A)
  let w := fun p => 1/((comp n p:ℚ)+1)
  have sub : T.filter (fun p => p∣2^a+1) ⊆ oddBases n :=
    (Finset.filter_subset ..).trans ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
  have upper := seed_mass_bound h ap _ sub (fun p m => (Finset.mem_filter.mp m).2)
  have low := cap h large A ac
  change ε < ∑p∈T,w p at low
  have parts := Finset.sum_filter_add_sum_filter_not T (fun p => p∣2^a+1) w
  have flat : T.filter (fun p => ¬p∣2^a+1) =
      (sharedRows n).filter (fun p => p.log2∉A ∧ ordTwo p∉A ∧ ¬p∣2^a+1) := by
    ext p; simp [T,and_assoc]
  rw [flat] at parts
  change (∑p∈T.filter (fun p => p∣2^a+1),w p)≤_ at upper
  change ε-_ < ∑p∈_,w p
  linarith

private lemma external_after_seed {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 2≤n.factorization 2) (b : ℚ)
    (ub : ∀S ⊆ (sharedRows n).erase 3, (∀p∈S,p∣2^n.factorization 2+1) →
      (∑p∈S,1/((comp n p:ℚ)+1))≤b) :
    (1-8/(2:ℚ)^n.factorization 2)/18-b ≤
      ∑p∈((sharedRows n).erase 3).filter (fun p => ¬p∣2^n.factorization 2+1),1/((comp n p:ℚ)+1) := by
  classical
  let T := (sharedRows n).erase 3
  let pred := fun p => p∣2^n.factorization 2+1
  let w := fun p => 1/((comp n p:ℚ)+1)
  have low := mass_shared_away_three h ha
  have parts := Finset.sum_filter_add_sum_filter_not T pred w
  have up := ub (T.filter pred) (Finset.filter_subset ..) (fun p m => (Finset.mem_filter.mp m).2)
  change (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈T,w p at low
  change (∑p∈T.filter pred,w p)≤b at up
  change _ ≤ ∑p∈T.filter (fun p => ¬pred p),w p
  linarith

/-- An explicit lower bound for overlap outside both the base 3 and the
prime factors of 2^a+1, valid for every binary exponent a ≥ 2. -/
theorem explicit_external_shared_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 2≤n.factorization 2) :
    let a := n.factorization 2
    (1-8/(2:ℚ)^a)/18 - ((a+1).log2+2)/(2:ℚ)^(a.factorization 2+1) ≤
      ∑p∈((sharedRows n).erase 3).filter (fun p => ¬p∣2^a+1),1/((comp n p:ℚ)+1) := by
  apply external_after_seed h ha
  intro S sub seed
  exact seed_mass_bound h (by omega) S ((sub.trans (Finset.erase_subset ..)).trans (Finset.filter_subset ..)) seed

private lemma small_fermat_no_divisor {a p : ℕ} (shape : a=8 ∨ a=16 ∨ a=32 ∨ a=64)
    (pp : p.Prime) (dv : p∣2^a+1) : 16*a<p := by
  by_contra! small
  have m : p∈Finset.range (16*a+1) := Finset.mem_range.mpr (by omega)
  have test (a : ℕ) (sh : a=8 ∨ a=16 ∨ a=32 ∨ a=64) :
      ∀y∈Finset.range (16*a+1), 2≤y → ¬ y∣2^a+1 := by
    rcases sh with rfl|rfl|rfl|rfl <;> decide +kernel
  exact (test a shape p m pp.two_le) dv

private lemma fermat_seed_mass {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2=2^j) (high : 3≤j) (S : Finset ℕ)
    (sub : S ⊆ oddBases n) (seed : ∀p∈S,p∣2^n.factorization 2+1) :
    (∑p∈S,1/((comp n p:ℚ)+1)) ≤ 1/25 := by
  let a := n.factorization 2
  change a=2^j at ha
  have apos : 0<a := by rw [ha]; positivity
  by_cases large : 7≤j
  · have grow (t : ℕ) (lb : 7≤t) : 25*(t+2)≤2^(t+1) := by
      induction t,lb using Nat.le_induction with
      | base => decide
      | succ t tpos ih =>
        rw [pow_succ (n:=t+1)]
        omega
    have exp : a.factorization 2=j := by rw [ha,Nat.factorization_pow_self Nat.prime_two]
    have lg : (a+1).log2≤j := by
      apply Nat.le_of_lt_succ
      apply (Nat.log2_lt (Nat.succ_ne_zero a)).mpr
      have ha2 : 1<2^j := Nat.one_lt_two_pow (by omega)
      change a=2^j at ha
      rw [ha,pow_succ]
      omega
    have le : 25*((a+1).log2+2)≤2^(a.factorization 2+1) := exp ▸
      (Nat.mul_le_mul_left 25 (Nat.add_le_add_right lg 2)).trans (grow j large)
    apply (seed_mass_bound h apos S sub seed).trans
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<25)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast le
  · have cases : j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    have shape : a=8 ∨ a=16 ∨ a=32 ∨ a=64 := by
      change a=2^j at ha
      rcases cases with rfl|rfl|rfl|rfl <;> norm_num at ha <;> omega
    have lo (p) (pm : p∈S) := small_fermat_no_divisor shape
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub pm)).2) (seed p pm)
    have dvd := Finset.prod_primes_dvd (2^a+1) (s:=S)
      (fun p m => (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub m)).2).prime) seed
    have cnt : 2^(2*S.card)≤2^(a+1) := calc
      _ = ∏_p∈S,2^2 := by rw [pow_mul,Finset.prod_const]
      _ ≤ ∏p∈S,p := Finset.prod_le_prod' (fun p m => by have := lo p m; rcases shape with v|v|v|v <;> omega)
      _ ≤ 2^a+1 := Nat.le_of_dvd (Nat.succ_pos _) dvd
      _ ≤ _ := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=a); omega
    have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cnt
    have pt (p) (pm : p∈S) : (1:ℚ)/((comp n p:ℚ)+1)≤1/(16*(a:ℚ)) := by
      have pp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (sub pm)).2
      have ep := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (sub pm)).2)
      have pw : p≤comp n p := by simpa only [comp,pow_one] using Nat.pow_le_pow_right pp.pos (show 1≤n.factorization p by omega)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 16*a≤comp n p+1 by have := lo p pm; omega)
    apply (Finset.sum_le_sum pt).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ)<25)).mpr
    rw [one_mul]
    exact_mod_cast (show S.card*25≤16*a by rcases shape with v|v|v|v <;> omega)

/-- On the entire power-of-two exponent branch a ≥ 8, exterior shared
rows away from 3 have reciprocal mass at least 1/100. -/
theorem external_shared_mass_power_two {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2=2^j) (large : 3≤j) :
    (1:ℚ)/100 ≤ ∑p∈((sharedRows n).erase 3).filter
        (fun p => ¬p∣2^n.factorization 2+1),1/((comp n p:ℚ)+1) := by
  have a8 : 8≤n.factorization 2 := ha ▸ Nat.pow_le_pow_right (by decide : 0<2) large
  have pow : (256:ℚ)≤2^n.factorization 2 := calc
    (256:ℚ)=2^8 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) a8
  have lim : (8:ℚ)/2^n.factorization 2 ≤ 1/32 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply le_trans _ (external_after_seed h (by omega) (1/25) (fun S sub seed =>
    fermat_seed_mass h ha large S ((sub.trans (Finset.erase_subset ..)).trans (Finset.filter_subset ..)) seed))
  linarith

/-- Every clean exterior row supplies a smaller, full exterior component:
a seed divisor is already supplied by the binary row. The chosen children
are disjoint even if we restrict the parent and child sizes by any cutoff. -/
theorem exterior_mass_at_cutoff {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 2≤n.factorization 2) (X : ℕ) :
    let O := (oddBases n).filter (fun p => ¬p∣2^n.factorization 2+1 ∧ comp n p≤X)
    (∑p∈O,1/((comp n p:ℚ)+1)) ≤ 3*∑p∈O.filter (fun p => p∈sharedRows n),1/((comp n p:ℚ)+1) := by
  classical
  intro O
  obtain ⟨two,many⟩ := two_odd_components h ha
  let G := O.filter (fun p => p∉sharedRows n)
  let w := fun p => 1/((comp n p:ℚ)+1)
  have child (p) (pm : p∈G) : ∃q∈O,feeds n q p := by
    obtain ⟨om,cl⟩ := Finset.mem_filter.mp pm
    obtain ⟨odd,_,size⟩ := Finset.mem_filter.mp om
    obtain ⟨q,qm,dv,full⟩ := one_child h many odd cl
    have cp : (halfRow n p).Coprime (n/halfRow n p) :=
      Classical.not_not.mp (fun fail => cl (Finset.mem_filter.mpr ⟨odd,fail⟩))
    have off : ¬q∣2^n.factorization 2+1 := by
      intro sd
      have more := sd.trans (other_row_dvd h odd two (Ne.symm (Finset.mem_erase.mp odd).1))
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2).ne_one
        (Nat.eq_one_of_dvd_coprimes cp dv more)
    have pos := half_pos h.2.ne' odd
    have lim := Nat.le_of_dvd (by omega : 0<halfRow n p) full
    have down : halfRow n p ≤ comp n p := by
      have := (component_data h.2.ne' odd).1; dsimp only [halfRow]; omega
    exact ⟨q,Finset.mem_filter.mpr ⟨qm,off,lim.trans (down.trans size)⟩,odd,cl,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2,dv,by omega⟩⟩
  choose! f mem edge using child
  have inj : Set.InjOn f ↑G := fun p pm q qm eq => feeds_unique h (edge p pm) (eq ▸ edge q qm)
  have point (p) (pm : p∈G) : 3*w p ≤ 2*w (f p) := by
    have e := edge p pm
    obtain ⟨om,full⟩ := feeds_data h many e
    have size := Nat.le_of_dvd (by have := half_pos h.2.ne' e.1; omega) full
    change comp n (f p)≤(comp n p+1)/2 at size
    have lb : (3:ℚ)≤comp n (f p) := by exact_mod_cast (component_data h.2.ne' om).1
    have ub : 2*(comp n (f p):ℚ)≤(comp n p:ℚ)+1 := by exact_mod_cast (show 2*comp n (f p)≤comp n p+1 by omega)
    dsimp only [w]; rw [mul_one_div,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have within : G.image f ⊆ O := by
    intro q qm; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp qm; exact mem p pm
  have upper : (∑p∈G,w (f p)) ≤ ∑p∈O,w p := calc
    _ = ∑p∈G.image f,w p := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => by dsimp [w]; positivity)
  have sum := Finset.sum_le_sum point
  rw [← Finset.mul_sum,← Finset.mul_sum] at sum
  have parts := Finset.sum_filter_add_sum_filter_not O (fun p => p∈sharedRows n) w
  change (∑p∈O.filter (fun p => p∈sharedRows n),w p)+(∑p∈G,w p)=_ at parts
  change (∑p∈O,w p)≤3*∑p∈O.filter (fun p => p∈sharedRows n),w p
  linarith only [sum,upper,parts]

/-- Globally, overlapping exterior rows carry at least a third of the
reciprocal mass of all exterior odd components. -/
theorem exterior_mass_le_three_shared {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 2≤n.factorization 2) :
    let O := (n.primeFactors.erase 2).filter (fun p => ¬p∣2^n.factorization 2+1)
    (∑p∈O,1/((comp n p:ℚ)+1)) ≤ 3*∑p∈O.filter (fun p =>
      let v := (p^n.factorization p+1)/2
      ¬v.Coprime (n/v)),1/((comp n p:ℚ)+1) := by
  classical
  intro O
  have cap := exterior_mass_at_cutoff h ha n
  have fil : (oddBases n).filter (fun p => ¬p∣2^n.factorization 2+1 ∧ comp n p≤n)=O := by
    ext p
    simp only [O,Finset.mem_filter]
    constructor
    · rintro ⟨pm,off,_⟩; exact ⟨pm,off⟩
    · rintro ⟨pm,off⟩
      exact ⟨pm,off,Nat.le_of_dvd h.2 (Nat.ordProj_dvd n p)⟩
  change (∑p∈(oddBases n).filter _,1/((comp n p:ℚ)+1)) ≤ 3*∑p∈((oddBases n).filter _).filter _,_ at cap
  rw [fil] at cap
  have eq : O.filter (fun p => p∈sharedRows n) = O.filter (fun p =>
      ¬(halfRow n p).Coprime (n/halfRow n p)) := by
    apply Finset.filter_congr
    intro p pm
    simp only [sharedRows,Finset.mem_filter,and_iff_right (Finset.mem_filter.mp pm).1]
  rw [eq] at cap
  exact cap

/-- The seed valuation estimates below are from PR 67518. -/
private lemma seed_not_seven {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) : p%8≠7 := by
  intro residue
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,eq⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inr residue)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have sq : (x^a)^2=(-1:ZMod p) := by
    rw [eq,mul_pow] at z
    linear_combination z
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by omega)

private lemma shifted_weight_le {p e : ℕ} (po : Odd p) :
    (p^e+1).factorization 2 ≤ (p+1).factorization 2 := by
  have one : 1 ≤ (p+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp
    (by obtain ⟨i,hi⟩ := po; omega)
  rcases Nat.even_or_odd' e with ⟨k,eq|eq⟩
  · have od := po.pow (n:=k)
    obtain ⟨j,hj⟩ := od
    have not4 : ¬4∣p^e+1 := by
      rw [eq,pow_mul',pow_two,hj]
      intro d; rcases d with ⟨t,ht⟩
      have h2 : 4*(j*j+j)+2=4*t := by nlinarith only [ht]
      omega
    have bound : (p^e+1).factorization 2<2 := by
      by_contra! high
      exact not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p^e+1≠0)).mpr high)
    omega
  · have oddFactor (k : ℕ) : ∃t, p^(2*k+1)+1=(p+1)*(2*t+1) := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨j,hj⟩ := po
        refine ⟨t+p^(2*k+1)*j,?_⟩
        rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
        nlinarith only [ht,congrArg (fun x : ℕ => p^(2*k+1)*(p+1)*x) hj]
    obtain ⟨t,ht⟩ := oddFactor k
    rw [eq,ht,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2∣2*t+1),add_zero]

private lemma seed_weight_le_two {p a e : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) :
    (p^e+1).factorization 2 ≤ 2 := by
  apply (shifted_weight_le (pp.odd_of_ne_two p2)).trans
  by_contra! high
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 3 ≤ (p+1).factorization 2 by omega)
  have x := seed_not_seven pp p2 dv
  norm_num at d; omega

private lemma all_even_binary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2∈n.primeFactors := by
  by_contra miss
  have np : ¬2∣n := fun dv => miss (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,h.2.ne'⟩)
  have no := Nat.factorization_eq_zero_of_not_dvd np
  have small := odd_card_bound h
  simp only [oddBases,Finset.erase_eq_of_notMem miss,no,zero_add] at small
  have val := inverse_product h
  by_cases empty : n.primeFactors=∅
  · rw [empty,Finset.prod_empty] at val; norm_num at val
  · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨q,one⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card=1)
    have qm : q∈oddBases n := Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ one ▸ Finset.mem_singleton_self _),one ▸ Finset.mem_singleton_self _⟩
    have lo : (2:ℚ)<comp n q := by exact_mod_cast (component_data h.2.ne' qm).1
    rw [one,Finset.prod_singleton] at val
    dsimp only [unitWeight] at val
    field_simp at val
    linarith

private lemma at_most_one_odd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (small : (oddBases n).card≤1) : n=6 := by
  have two := all_even_binary h
  have ep := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors two)
  have a : n.factorization 2=1 := by
    by_contra ne
    have := (two_odd_components h (by omega)).2
    omega
  have val := odd_component_product h two
  have bin : unitWeight (comp n 2)=2/3 := by norm_num [unitWeight,comp,a]
  rw [bin] at val
  by_cases empty : oddBases n=∅
  · have cl : components n=∅ := by simp [components,empty]
    rw [cl,Finset.prod_empty] at val; norm_num at val
  · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨q,one⟩ := Finset.card_eq_one.mp (by omega : (oddBases n).card=1)
    have form : components n={comp n q} := by simp only [components,one,Finset.image_singleton]
    rw [form,Finset.prod_singleton] at val
    have vr : (comp n q:ℚ)=3 := by dsimp only [unitWeight] at val; field_simp at val; linarith
    have x : comp n q=3 := by exact_mod_cast vr
    have eq := (Nat.prod_primeFactors_pow_factorization h.2.ne').symm
    change ∏p∈n.primeFactors,comp n p=n at eq
    rw [←Finset.mul_prod_erase n.primeFactors (comp n) two] at eq
    change comp n 2*(∏p∈oddBases n,comp n p)=n at eq
    rw [one,Finset.prod_singleton,x] at eq
    simpa [comp,a] using eq.symm

private lemma all_seed_impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (many : 1<(oddBases n).card) (seed : ∀p∈oddBases n,p∣2^n.factorization 2+1) : False := by
  classical
  let a := n.factorization 2
  let P := oddBases n
  have two := all_even_binary h
  have ap : 0<a := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors two)
  have pr {p} (pm : p∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp pm).2
  have ub (p) (pm : p∈P) : (comp n p+1).factorization 2≤2 :=
    seed_weight_le_two (pr pm) (Finset.mem_erase.mp pm).1 (seed p pm)
  have bal : (∏p∈n.primeFactors,(comp n p+1))=2*n := by
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have total := congrArg (fun m : ℕ => m.factorization 2) bal
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero _),Nat.factorization_mul (by decide) h.2.ne',
    Finsupp.add_apply,Nat.prime_two.factorization_self,←Finset.add_sum_erase n.primeFactors _ two] at total
  have even : 2∣comp n 2 := dvd_pow_self 2 (by omega : a≠0)
  have zero := Nat.factorization_eq_zero_of_not_dvd (show ¬2∣comp n 2+1 by omega)
  rw [zero,zero_add] at total
  have sum := Finset.sum_le_sum ub
  simp only [Finset.sum_const,smul_eq_mul] at sum
  change (∑p∈P,(comp n p+1).factorization 2)=1+a at total
  have cap : a+1≤2*P.card := by omega
  have other (p) (pm : p∈P.erase 3) : 4≤p := by
    obtain ⟨diff,om⟩ := Finset.mem_erase.mp pm
    have p2 := (Finset.mem_erase.mp om).1
    have := (pr om).two_le
    omega
  have base : 4^(P.erase 3).card ≤ ∏p∈P.erase 3,p := by
    rw [←Finset.prod_const]; exact Finset.prod_le_prod' other
  have simpbound : 3*4^P.card ≤ 4*∏p∈P,p := by
    by_cases m : 3∈P
    · calc
        3*4^P.card = 12*(4^(P.erase 3).card) := by rw [←Finset.card_erase_add_one m,pow_succ]; ring
        _ ≤ 12*∏p∈P.erase 3,p := Nat.mul_le_mul_left 12 base
        _ = 4*∏p∈P,p := by rw [←Finset.mul_prod_erase P (fun p => p) m]; ring
    · rw [Finset.erase_eq_of_notMem m] at base
      exact Nat.mul_le_mul (by decide : 3≤4) base
  have dvd := Finset.prod_primes_dvd (2^a+1) (s:=P) (fun p m => (pr m).prime) seed
  have upper := simpbound.trans (Nat.mul_le_mul_left 4 (Nat.le_of_dvd (Nat.succ_pos _) dvd))
  have low := Nat.pow_le_pow_right (by decide : 0<2) cap
  rw [pow_succ,pow_mul] at low
  norm_num at low
  have tiny : 2^a≤2 := by omega
  have aa : a≤1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by simpa using tiny : 2^a ≤ 2^1)
  have a1 : a=1 := by omega
  have sub : P ⊆ {3} := by
    intro p pm
    have div : p∣2^a+1 := seed p pm
    rw [a1] at div
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (pr pm) (by decide : Nat.Prime 3)).mp (by simpa using div))
  have card := Finset.card_le_card sub
  simp only [Finset.card_singleton] at card
  exact (not_le_of_gt many) card

/-- Exactly one unitary perfect number has no overlapping exterior prime.
Here exterior means outside the prime divisors of the binary shift. -/
theorem no_external_overlap_iff_six (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      ∀p∈sharedRows n,p∣2^n.factorization 2+1) ↔ n=6 := by
  classical
  constructor
  · rintro ⟨h,inside⟩
    by_cases few : (oddBases n).card≤1
    · exact at_most_one_odd h few
    exfalso
    have many : 1<(oddBases n).card := by omega
    apply all_seed_impossible h many
    intro p pm
    by_contra off
    let O := (oddBases n).filter (fun q => ¬q∣2^n.factorization 2+1)
    have om : p∈O := Finset.mem_filter.mpr ⟨pm,off⟩
    obtain ⟨r,rm,least⟩ := O.exists_min_image (comp n) ⟨p,om⟩
    obtain ⟨odd,nseed⟩ := Finset.mem_filter.mp rm
    have clean : r∉sharedRows n := fun m => nseed (inside r m)
    obtain ⟨q,qm,qd,full⟩ := one_child h many odd clean
    have cp : (halfRow n r).Coprime (n/halfRow n r) :=
      Classical.not_not.mp (fun bad => clean (Finset.mem_filter.mpr ⟨odd,bad⟩))
    have outside : ¬q∣2^n.factorization 2+1 := by
      intro sq
      have dv := sq.trans (other_row_dvd h odd (all_even_binary h) (Ne.symm (Finset.mem_erase.mp odd).1))
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2).ne_one
        (Nat.eq_one_of_dvd_coprimes cp qd dv)
    have le := least q (Finset.mem_filter.mpr ⟨qm,outside⟩)
    have high := (component_data h.2.ne' odd).1
    have up := Nat.le_of_dvd (by have := half_pos h.2.ne' odd; omega) full
    change comp n q≤(comp n r+1)/2 at up
    omega
  · rintro rfl
    exact ⟨Erdos1052.isUnitaryPerfect_6,by decide +kernel⟩

private abbrev recipNat (x : ℕ) : ℚ := 1/(x:ℚ)

private lemma dyadic_tail (S : Finset ℕ) (k : ℕ)
    (cover : ∀ x∈S, ∃ j, x = 2^(k+j)) :
    (∑x∈S,recipNat x) ≤ 2/(2:ℚ)^k := by
  classical
  choose! j hj using cover
  let J := S.image j
  let B := J.sup id + 1
  have inc : S ⊆ (Finset.range B).image (fun i => 2^(k+i)) := by
    intro x xm
    have mem : j x ∈ J := Finset.mem_image_of_mem j xm
    have hi := Finset.le_sup (f:=id) mem
    exact Finset.mem_image.mpr ⟨j x,Finset.mem_range.mpr (by dsimp [B]; simpa using Nat.lt_succ_of_le hi),(hj x xm).symm⟩
  have geom (b : ℕ) : (∑i∈Finset.range b,recipNat (2^(k+i))) =
      2/(2:ℚ)^k - 2/(2:ℚ)^(k+b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [recipNat,Nat.cast_pow,Nat.cast_ofNat,Nat.add_succ,pow_succ]
      ring
  calc
    _ ≤ ∑x∈(Finset.range B).image (fun i => 2^(k+i)),recipNat x :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by dsimp [recipNat]; positivity)
    _ = ∑i∈Finset.range B,recipNat (2^(k+i)) := Finset.sum_image (by
      intro i _ j _ eq
      have h' := pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ)≠1) eq
      omega)
    _ ≤ _ := by rw [geom]; exact sub_le_self _ (by positivity)

private lemma pure_shift_bound (S : Finset ℕ)
    (shape : ∀x∈S, x=32 ∨ x=128 ∨ ∃j, x=2^(10+j)) :
    (∑x∈S,recipNat x) ≤ 21/512 := by
  classical
  have tail := dyadic_tail ((S.erase 32).erase 128) 10 (by
    intro x m
    have m' := Finset.mem_of_mem_erase m
    exact ((shape x (Finset.mem_of_mem_erase m')).resolve_left (Finset.ne_of_mem_erase m')).resolve_left
      (Finset.ne_of_mem_erase m))
  have step (V : Finset ℕ) (x : ℕ) : (∑y∈V,recipNat y) ≤ recipNat x + ∑y∈V.erase x,recipNat y := by
    by_cases mem : x∈V
    · exact (Finset.add_sum_erase V _ mem).symm.le
    · rw [Finset.erase_eq_of_notMem mem]; exact le_add_of_nonneg_left (by dsimp [recipNat]; positivity)
  have a := step S 32
  have b := step (S.erase 32) 128
  norm_num [recipNat] at a b tail ⊢
  linarith

/-- A finite family of even integers supported on 2 and Q. Charging each
integer with an odd prime factor to its quotient by one such prime gives
a reciprocal-sum bound without counting multiplicities of representations. -/
private lemma mixed_shift_bound (N : ℕ) (Q A : Finset ℕ)
    (oddQ : ∀q∈Q, Odd q)
    (admissible : ∀ x∈A, 0<x ∧ x≤N ∧ 2∣x ∧ ∀q∈x.primeFactors, q≠2 → q∈Q)
    (mixed : ∀ x∈A, ∃ q∈Q, q∣x) :
    (∑x∈A,recipNat x) ≤ (∑q∈Q,recipNat q)*(1+∑x∈A,recipNat x) ∨
    1 ≤ ∑q∈Q,recipNat q := by
  classical
  let D := (Finset.Icc 1 N).filter fun x => 2∣x ∧ ∀q∈x.primeFactors, q≠2 → q∈Q
  let pure := fun x : ℕ => ¬∃ q∈Q, q∣x
  let M := D.filter fun x => ¬pure x
  let R := ∑q∈Q,recipNat q
  let E := ∑x∈M,recipNat x
  have am : A⊆M := by
    intro x xm
    obtain ⟨xp,xn,xe,fac⟩ := admissible x xm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨xp,xn⟩,xe,fac⟩,
      fun hp => hp (mixed x xm)⟩
  have ae : (∑x∈A,recipNat x) ≤ E :=
    Finset.sum_le_sum_of_subset_of_nonneg am (fun _ _ _ => by dsimp [recipNat]; positivity)
  have pure_cap : (∑x∈D.filter pure,recipNat x) ≤ 1 := by
    apply (dyadic_tail _ 1 _).trans (by norm_num)
    intro x xm
    obtain ⟨xd,pur⟩ := Finset.mem_filter.mp xm
    obtain ⟨ran,even,fac⟩ := Finset.mem_filter.mp xd
    have xp := (Finset.mem_Icc.mp ran).1
    have xc : ordCompl[2] x=1 := by
      by_contra ne
      obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd ne
      have xn : x≠0 := by omega
      have qx := dv.trans (Nat.ordCompl_dvd x 2)
      have q2 : q≠2 := fun eq => Nat.not_dvd_ordCompl Nat.prime_two xn (eq ▸ dv)
      exact pur ⟨q,fac q (Nat.mem_primeFactors.mpr ⟨pr,qx,xn⟩) q2,qx⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self x 2
    rw [xc,Nat.mul_one] at eq
    have ep := Nat.prime_two.factorization_pos_of_dvd (by omega : x≠0) even
    exact ⟨x.factorization 2-1,by rw [show 1+(x.factorization 2-1)=x.factorization 2 by omega]; exact eq.symm⟩
  have total : (∑x∈D,recipNat x) ≤ 1+E := by
    have parts := Finset.sum_filter_add_sum_filter_not D pure recipNat
    change _+E=_ at parts
    linarith
  have per (q) (qm : q∈Q) :
      (∑x∈D.filter (q∣·),recipNat x) ≤ recipNat q * ∑x∈D,recipNat x := by
    let F := D.filter (q∣·)
    let f := fun x : ℕ => x / q
    have sub : F.image f ⊆ D := by
      intro y ym
      obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp ym
      obtain ⟨xd,qx⟩ := Finset.mem_filter.mp xm
      obtain ⟨ran,even,fac⟩ := Finset.mem_filter.mp xd
      obtain ⟨xp,xN⟩ := Finset.mem_Icc.mp ran
      have qp : 0<q := (oddQ q qm).pos
      have dv : f x ∣ x := Nat.div_dvd_of_dvd qx
      have yp : 0<f x := Nat.div_pos (Nat.le_of_dvd xp qx) qp
      have eq : f x*q=x := Nat.div_mul_cancel qx
      have ey : 2∣f x := (Nat.prime_two.dvd_mul.mp (eq ▸ even)).resolve_right
        (by simpa [←Nat.not_even_iff_odd,even_iff_two_dvd] using oddQ q qm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨yp,(Nat.div_le_self ..).trans xN⟩,ey,fun p pm p2 =>
        fac p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pm,(Nat.dvd_of_mem_primeFactors pm).trans dv,by omega⟩) p2⟩
    have inj : Set.InjOn f ↑F := by
      intro x xm y ym eq
      have xx := Nat.div_mul_cancel (Finset.mem_filter.mp xm).2
      have yy := Nat.div_mul_cancel (Finset.mem_filter.mp ym).2
      exact xx.symm.trans ((congrArg (·*q) eq).trans yy)
    have scale (x) (xm : x∈F) : recipNat x=recipNat q*recipNat (f x) := by
      have eq : f x*q=x := Nat.div_mul_cancel (Finset.mem_filter.mp xm).2
      conv_lhs => rw [←eq]
      simp only [recipNat,Nat.cast_mul]; ring
    change (∑x∈F,recipNat x)≤_
    calc
      _ = ∑x∈F,recipNat q*recipNat (f x) := Finset.sum_congr rfl scale
      _ = recipNat q*∑y∈F.image f,recipNat y := by rw [Finset.mul_sum,Finset.sum_image inj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => by dsimp [recipNat]; positivity)) (by dsimp [recipNat]; positivity)
  have hit (x) (xm : x∈M) : recipNat x ≤ ∑q∈Q,if q∣x then recipNat x else 0 := by
    obtain ⟨q,qm,qx⟩ := Classical.not_not.mp (Finset.mem_filter.mp xm).2
    have z := Finset.single_le_sum (f:=fun q => if q∣x then recipNat x else 0)
      (fun q (_ : q∈Q) => by split <;> simp [recipNat]) qm
    simpa only [if_pos qx] using z
  have bound : E ≤ R*(1+E) := calc
    _ ≤ ∑x∈M,∑q∈Q,if q∣x then recipNat x else 0 := Finset.sum_le_sum hit
    _ = ∑q∈Q,∑x∈M.filter (q∣·),recipNat x := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ ≤ ∑q∈Q,recipNat q * ∑x∈D,recipNat x := Finset.sum_le_sum fun q qm =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.filter_subset ..))
        (fun _ _ _ => by dsimp [recipNat]; positivity)).trans (per q qm)
    _ = R*∑x∈D,recipNat x := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left total (Finset.sum_nonneg fun _ _ => by dsimp [recipNat]; positivity)
  by_cases large : 1≤R
  · exact Or.inr large
  · left
    change _ ≤ R*(1+_)
    nlinarith only [bound,mul_nonneg (sub_nonneg.mpr ae) (sub_nonneg.mpr (le_of_not_ge large))]

/-- Odd target primes that divide both a half-shift and its complementary factor. -/
private abbrev splitOddPrimes (n : ℕ) : Finset ℕ :=
  (oddBases n).filter fun q => ∃p∈oddBases n, q∣halfRow n p ∧ q∣n/halfRow n p

theorem split_prime_square_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q∈splitOddPrimes n) : q^2∣n := by
  obtain ⟨_,p,pm,u,v⟩ := Finset.mem_filter.mp qm
  simpa only [pow_two,Nat.mul_div_cancel' (half_dvd h pm)] using Nat.mul_dvd_mul u v

private lemma terminal_prime_splits {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈terminalRows n) (pr : q.Prime) (q2 : q≠2) (dvd : q∣comp n p+1) :
    q∈splitOddPrimes n := by
  obtain ⟨om,terminal⟩ := Finset.mem_filter.mp pm
  have eq : comp n p+1=2*halfRow n p := by
    have odd := Nat.odd_iff.mp (component_data h.2.ne' om).2
    dsimp only [halfRow]; omega
  have qh : q∣halfRow n p := (pr.dvd_mul.mp (eq ▸ dvd)).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have hd := half_dvd h om
  have qm : q∈oddBases n := Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨pr,qh.trans hd,h.2.ne'⟩⟩
  refine Finset.mem_filter.mpr ⟨qm,p,om,qh,?_⟩
  by_contra no
  have hn := h.2.ne'
  have hp := half_pos hn om
  have prod := Nat.mul_div_cancel' hd
  have quo : n/halfRow n p ≠ 0 := by
    intro z; rw [z,Nat.mul_zero] at prod; exact hn prod.symm
  have vals := congrArg (fun t : ℕ => t.factorization q) prod
  simp [Nat.factorization_mul (by omega : halfRow n p≠0) quo,Nat.factorization_eq_zero_of_not_dvd no] at vals
  apply terminal q qm
  change q^n.factorization q ∣ halfRow n p
  rw [←vals]; exact Nat.ordProj_dvd ..

private lemma prime_base_of_factor {n p q x : ℕ} (pm : p∈oddBases n) (pr : q.Prime)
    (eq : comp n p=x) (d : q∣x) : q=p :=
  (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp pm).2)).mp
    (pr.dvd_of_dvd_pow (eq ▸ d : q ∣ comp n p))

private lemma binary_shift_shape {n p b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈oddBases n) (p3 : p≠3) (seven : comp n p≠7)
    (eq : comp n p+1=2^b) : comp n p+1=32 ∨ comp n p+1=128 ∨ ∃j,comp n p+1=2^(10+j) := by
  by_cases large : 10≤b
  · exact Or.inr (Or.inr ⟨b-10,by rwa [Nat.add_sub_of_le large]⟩)
  have small : b≤9 := by omega
  have big := (component_data h.2.ne' pm).1
  have t3 (x : ℕ) (val : comp n p=x) (dvd : 3∣x) : False :=
    p3 (prime_base_of_factor pm (by decide : Nat.Prime 3) val dvd).symm
  interval_cases b <;> norm_num1 at eq <;> first
    | omega
    | exact (t3 3 (by omega) (by decide)).elim
    | exact (t3 15 (by omega) (by decide)).elim
    | exact (t3 63 (by omega) (by decide)).elim
    | exact (t3 255 (by omega) (by decide)).elim
    | have val : comp n p=511 := by omega
      have x := prime_base_of_factor pm (by decide : Nat.Prime 7) val (by decide)
      have y := prime_base_of_factor pm (by decide : Nat.Prime 73) val (by decide)
      omega

private lemma weight_after_erase (S : Finset ℕ) (v : ℕ → ℚ) (z : ℕ) (c : ℚ)
    (vc : ∀p∈S,0≤v p) (cb : c≤1) (vz : z∈S → c≤v z) :
    c*(∏p∈S.erase z,v p) ≤ ∏p∈S,v p := by
  classical
  by_cases mem : z∈S
  · rw [←Finset.mul_prod_erase S v mem]
    exact mul_le_mul_of_nonneg_right (vz mem) (Finset.prod_nonneg fun _ m => vc _ (Finset.mem_of_mem_erase m))
  · rw [Finset.erase_eq_of_notMem mem]
    exact mul_le_of_le_one_left (Finset.prod_nonneg vc) cb

private lemma odd_inverse_abundancy {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∈n.primeFactors) :
    (∏p∈oddBases n,unitWeight (comp n p))=((1:ℚ)+1/(2:ℚ)^n.factorization 2)/2 := by
  have eq := odd_component_product h two
  have inj := (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n).mono (show (↑(oddBases n) : Set ℕ) ⊆ ↑n.primeFactors from Finset.erase_subset _ _)
  rw [show (∏x∈components n,unitWeight x)=∏p∈oddBases n,unitWeight (comp n p) from Finset.prod_image inj] at eq
  dsimp only [unitWeight,comp] at eq ⊢
  push_cast at eq ⊢
  field_simp at eq ⊢
  linarith

private lemma endpoint_nonneg {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p∈oddBases n) :
    0≤endpointWeight (comp n p) := by
  have big : (2:ℚ)<comp n p := by exact_mod_cast (component_data h.2.ne' pm).1
  dsimp [endpointWeight]; apply div_nonneg <;> linarith

private lemma endpoint_at_seven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : 7∈oddBases n) :
    (3:ℚ)/4 ≤ endpointWeight (comp n 7) := by
  have dvd := Nat.dvd_ordProj_of_dvd h.2.ne' (by decide : Nat.Prime 7)
    (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp pm).2)
  have xl : 7≤comp n 7 := Nat.le_of_dvd (by dsimp [comp]; positivity) dvd
  have big : (7:ℚ)≤comp n 7 := by exact_mod_cast xl
  dsimp [endpointWeight]; apply (le_div_iff₀ (by positivity)).mpr; linarith

private lemma endpoint_product_on_closed_rows {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (S D : Finset ℕ) (sub : S⊆oddBases n) (ds : D⊆S)
    (cover : ∀p∈S,p∉D → ∃q∈S,comp n q∣halfRow n p) :
    (∏p∈D,endpointWeight (comp n p)) ≤ ∏p∈S,unitWeight (comp n p) := by
  have all := product_on_closed_rows h S D sub cover
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ds] at all
  apply le_trans _ all
  apply Finset.prod_le_prod (fun p pm => endpoint_nonneg h (sub (ds pm)))
  intro p _
  calc endpointWeight (comp n p) = unitWeight (comp n p)*reserve (comp n p) := by
         dsimp [endpointWeight,unitWeight,reserve]; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left (potential_ge ..) (by dsimp [unitWeight]; positivity)

/-- At odd binary exponent the seed already supplies 3. Every other
full component in a half-shift has base different from 3, so 3 and 7
may both be omitted from the terminal-row mass estimate. -/
theorem odd_terminal_mass_away_three_seven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 2≤n.factorization 2) (ao : Odd (n.factorization 2)) :
    (1-8/(2:ℚ)^n.factorization 2)/18 ≤
      ∑p∈((terminalRows n).erase 3).erase 7,1/((comp n p:ℚ)+1) := by
  classical
  let P := oddBases n
  let S := P.erase 3
  let D := (terminalRows n).erase 3
  let w := fun p => unitWeight (comp n p)
  let v := fun p => endpointWeight (comp n p)
  have two := (two_odd_components h ha).1
  have seed : 3∣2^n.factorization 2+1 := by simpa using ao.nat_add_dvd_pow_add_pow 2 1
  have sd : D⊆S := Finset.erase_subset_erase _ (Finset.filter_subset ..)
  have sm : S⊆P := Finset.erase_subset ..
  have cover (p) (pm : p∈S) (miss : p∉D) : ∃q∈S,comp n q∣halfRow n p := by
    have pb := sm pm
    have nterm : p∉terminalRows n := fun t => miss (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase pm),t⟩)
    obtain ⟨q,qm,dv⟩ := terminal_cover n p pb nterm
    refine ⟨q,Finset.mem_erase.mpr ⟨?_,qm⟩,dv⟩
    rintro rfl
    have co := seed.trans (other_row_dvd h pb two (Ne.symm (Finset.mem_erase.mp pb).1))
    exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) h.2.ne' (co.trans
      (Nat.div_dvd_div_left (half_dvd h pb) dv))
  have all' := endpoint_product_on_closed_rows h S D sm sd cover
  change (∏p∈D,v p) ≤ ∏p∈S,w p at all'
  have three := weight_after_erase P w 3 (3/4) (fun _ _ => by dsimp [w,unitWeight]; positivity) (by norm_num) (by
    intro m
    have big : (3:ℚ)≤comp n 3 := by exact_mod_cast (component_data h.2.ne' m).1
    dsimp [w,unitWeight]; apply (le_div_iff₀ (by positivity)).mpr; linarith)
  have seven := weight_after_erase D v 7 (3/4) (fun _ m => endpoint_nonneg h (sm (sd m))) (by norm_num)
    (fun m => endpoint_at_seven h (sm (sd m)))
  have loss := product_loss (D.erase 7) (comp n) (fun p m =>
    (component_data h.2.ne' (sm (sd (Finset.mem_of_mem_erase m)))).1)
  have bound : (9:ℚ)/16*(1-2*(∑p∈D.erase 7,1/((comp n p:ℚ)+1))) ≤ ∏p∈P,w p := by
    change (3:ℚ)/4*(∏p∈S,w p)≤_ at three
    change _ ≤ ∏p∈D.erase 7,v p at loss
    linarith only [three,seven,all',loss]
  rw [show (∏p∈P,w p)=((1:ℚ)+1/(2:ℚ)^n.factorization 2)/2 from odd_inverse_abundancy h two] at bound
  change (1-8/(2:ℚ)^n.factorization 2)/18 ≤ ∑p∈D.erase 7,1/((comp n p:ℚ)+1)
  rw [show 8/(2:ℚ)^n.factorization 2=8*(1/(2:ℚ)^n.factorization 2) by ring]
  linarith only [bound]

private theorem terminal_mixed_family {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (subT : T ⊆ (terminalRows n).erase 3)
    (missSeven : ∀p∈T,comp n p≠7)
    (lb : ℚ)
    (mass : lb+21/512 ≤ ∑p∈T,1/((comp n p:ℚ)+1)) :
    ∃ A : Finset ℕ, lb ≤ ∑x∈A,recipNat x ∧
      (∀ x∈A, 0<x ∧ x≤n+1 ∧ 2∣x ∧ ∀q∈x.primeFactors, q≠2 → q∈splitOddPrimes n) ∧
      (∀ x∈A, ∃ q∈splitOddPrimes n, q∣x) ∧
      ∀ x∈A, ∃ p∈T, x=comp n p+1 := by
  classical
  let u := fun p : ℕ => comp n p+1
  let V := T.image u
  let binary := fun x : ℕ => ∃b : ℕ,x=2^b
  let A := V.filter fun x => ¬binary x
  have tbase {p} (pm : p∈T) : p∈oddBases n := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (subT pm))).1
  have inj : Set.InjOn u ↑T := by
    intro p pm q qm e
    apply OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n (Finset.mem_erase.mp (tbase pm)).2 (Finset.mem_erase.mp (tbase qm)).2
    exact Nat.add_right_cancel e
  have high : lb+21/512 ≤ ∑x∈V,recipNat x := by
    dsimp only [V]; rw [Finset.sum_image inj]
    simpa [u,recipNat] using mass
  have pb : (∑x∈V.filter binary,recipNat x) ≤ 21/512 := by
    apply pure_shift_bound
    intro x xm
    obtain ⟨vm,b,eq⟩ := Finset.mem_filter.mp xm
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp vm
    exact binary_shift_shape h (tbase pm) (Finset.ne_of_mem_erase (subT pm)) (missSeven p pm) eq
  have pos : lb ≤ ∑x∈A,recipNat x := by
    have part := Finset.sum_filter_add_sum_filter_not V binary recipNat
    change _+(∑x∈A,recipNat x)=_ at part
    linarith
  refine ⟨A,pos,?_,?_,?_⟩
  · intro x xm
    obtain ⟨vm,_⟩ := Finset.mem_filter.mp xm
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp vm
    have od := Nat.odd_iff.mp (component_data h.2.ne' (tbase pm)).2
    have le := Nat.le_of_dvd h.2 (Nat.ordProj_dvd n p)
    change comp n p ≤ n at le
    refine ⟨by dsimp [u]; omega,by dsimp [u]; omega,by dsimp [u]; omega,?_⟩
    intro q qm q2
    exact terminal_prime_splits h (Finset.mem_of_mem_erase (subT pm)) (Nat.prime_of_mem_primeFactors qm) q2
      (Nat.dvd_of_mem_primeFactors qm)
  · intro x xm
    obtain ⟨vm,nb⟩ := Finset.mem_filter.mp xm
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp vm
    let x := u p
    have ne : x≠0 := by dsimp [x,u]; omega
    have diff : ordCompl[2] x≠1 := by
      intro eq
      apply nb
      exact ⟨x.factorization 2,by simpa only [eq,Nat.mul_one] using (Nat.ordProj_mul_ordCompl_eq_self x 2).symm⟩
    obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd diff
    have q2 : q≠2 := fun eq => Nat.not_dvd_ordCompl Nat.prime_two ne (eq ▸ dv)
    have qx := dv.trans (Nat.ordCompl_dvd x 2)
    exact ⟨q,terminal_prime_splits h (Finset.mem_of_mem_erase (subT pm)) pr q2 qx,qx⟩
  · intro x xm
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp xm).1
    exact ⟨p,pm,eq.symm⟩

private theorem split_mass_from_terminals {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (subT : T ⊆ (terminalRows n).erase 3)
    (missSeven : ∀p∈T,comp n p≠7)
    (lb : ℚ) (poslb : 0<lb)
    (mass : lb+21/512 ≤ ∑p∈T,1/((comp n p:ℚ)+1)) :
    lb/(1+lb) ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  let Q := splitOddPrimes n
  obtain ⟨A,pos,adm,mix,_⟩ := terminal_mixed_family h T subT missSeven lb mass
  have charge := mixed_shift_bound (n+1) Q A (fun q qm =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp qm).1).2).odd_of_ne_two
      (Finset.mem_erase.mp (Finset.mem_filter.mp qm).1).1) adm mix
  change lb/(1+lb) ≤ ∑q∈Q,recipNat q
  apply (div_le_iff₀ (by linarith : 0<1+lb)).mpr
  rcases charge with c|c
  · by_cases r : 1≤∑q∈Q,recipNat q
    · nlinarith only [r,poslb,mul_nonneg poslb.le (sub_nonneg.mpr r)]
    · have term := mul_nonneg (sub_nonneg.mpr pos) (sub_nonneg.mpr (le_of_not_ge r))
      nlinarith only [c,term]
  · nlinarith only [c,poslb,mul_nonneg poslb.le (sub_nonneg.mpr c)]

/-- At binary exponent at least five, either the exponent is even and
7 occurs exactly once, or the split odd target primes have positive
reciprocal mass uniformly over n. -/
theorem odd_binary_or_missing_seven_split_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (branch : Odd (n.factorization 2) ∨ n.factorization 7≠1) :
    (1:ℚ)/1537 ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  have hi := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have mb : (1:ℚ)/1536+21/512 ≤ (1-8/(2:ℚ)^n.factorization 2)/18 := by
    have z : (8:ℚ)/2^n.factorization 2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by norm_num at hi; linarith)
    linarith
  rw [show (1:ℚ)/1537=(1/1536)/(1+1/1536) by norm_num]
  rcases branch with ao|seven
  · apply split_mass_from_terminals h (((terminalRows n).erase 3).erase 7) (Finset.erase_subset ..) _ _ (by norm_num)
      (mb.trans (odd_terminal_mass_away_three_seven h (by omega) ao))
    intro p pm val
    exact Finset.ne_of_mem_erase pm (prime_base_of_factor
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase pm))).1
      (by decide : Nat.Prime 7) val (by decide)).symm
  · apply split_mass_from_terminals h ((terminalRows n).erase 3) (fun _ m => m) _ _ (by norm_num)
      (mb.trans (terminal_mass_away_three h (by omega)))
    intro p pm val
    have p7 := prime_base_of_factor (Finset.mem_filter.mp (Finset.mem_of_mem_erase pm)).1
      (by decide : Nat.Prime 7) val (by decide)
    subst p
    have ep : 7^n.factorization 7=7^1 := by simpa [comp] using val
    exact seven (pow_right_injective₀ (by decide : 0<(7:ℕ)) (by decide) ep)

private lemma split_from_distinct_shifts {n r s q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (ne : r≠s)
    (pr : q.Prime) (q2 : q≠2) (rd : q∣comp n r+1) (sd : q∣comp n s+1) :
    q∈splitOddPrimes n := by
  have step {j k} (jm : j∈oddBases n) (km : k∈n.primeFactors) (diff : k≠j)
      (jd : q∣comp n j+1) (kd : q∣comp n k+1) : q∈splitOddPrimes n := by
    have eq : comp n j+1=2*halfRow n j := by
      have odd := Nat.odd_iff.mp (component_data h.2.ne' jm).2
      dsimp only [halfRow]; omega
    have qh := (pr.dvd_mul.mp (eq ▸ jd)).resolve_left
      (fun d => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr
      ⟨pr,qh.trans (half_dvd h jm),h.2.ne'⟩⟩,j,jm,qh,kd.trans (other_row_dvd h jm km diff)⟩
  by_cases r2 : r=2
  · exact step (Finset.mem_erase.mpr ⟨by omega,sm⟩) rm ne sd rd
  · exact step (Finset.mem_erase.mpr ⟨r2,rm⟩) sm ne.symm rd sd

/-- Splitting is equivalent to appearing in two distinct factors in the original
unitary divisor-sum identity. The binary factor is included among the sources. -/
theorem mem_split_iff_two_shifts {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    q∈splitOddPrimes n ↔ q.Prime ∧ q≠2 ∧ ∃r∈n.primeFactors,∃s∈n.primeFactors,
      r≠s ∧ q∣comp n r+1 ∧ q∣comp n s+1 := by
  constructor
  · intro m
    obtain ⟨qm,r,rm,qd,co⟩ := Finset.mem_filter.mp m
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp qm).2
    have den : n/halfRow n r=∏s∈n.primeFactors.erase r,(comp n s+1) := by
      calc
        _ = (halfRow n r*(∏s∈n.primeFactors.erase r,(comp n s+1)))/halfRow n r :=
          congrArg (·/halfRow n r) (row_product h rm)
        _ = _ := Nat.mul_div_cancel_left _ (by have := half_pos h.2.ne' rm; omega)
    rw [den] at co
    obtain ⟨s,sm,sd⟩ := (pr.prime.dvd_finsetProd_iff _).mp co
    exact ⟨pr,(Finset.mem_erase.mp qm).1,r,(Finset.mem_erase.mp rm).2,s,Finset.mem_of_mem_erase sm,
      (Finset.ne_of_mem_erase sm).symm,qd.trans (other_half_dvd_shift h.2.ne' rm),sd⟩
  · rintro ⟨pr,q2,r,rm,s,sm,ne,rd,sd⟩
    exact split_from_distinct_shifts h rm sm ne pr q2 rd sd

/-- An odd prime that is supplied by a row and is not split receives its
entire valuation from that row, including when the supplier is the binary shift. -/
private lemma sole_shift_valuation {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rm : r∈n.primeFactors) (pr : q.Prime) (q2 : q≠2) (rd : q∣comp n r+1)
    (no : q∉splitOddPrimes n) : n.factorization q=(comp n r+1).factorization q := by
  let K := ∏s∈n.primeFactors.erase r, (comp n s+1)
  have kp : 0<K := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have noK : ¬q∣K := by
    intro dq
    obtain ⟨s,m,sd⟩ := (pr.prime.dvd_finsetProd_iff _).mp dq
    exact no (split_from_distinct_shifts h rm (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm pr q2 rd sd)
  have bal : (comp n r+1)*K=2*n := by
    rw [show (comp n r+1)*K = ∏s∈n.primeFactors,(comp n s+1) from Finset.mul_prod_erase _ (fun s => comp n s+1) rm]
    simpa only [comp,Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have vals := congrArg (fun x : ℕ => x.factorization q) bal
  have no2 : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
  simpa only [Nat.factorization_mul (Nat.succ_ne_zero _) kp.ne',
    Nat.factorization_mul (by decide : (2:ℕ)≠0) h.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd noK,Nat.factorization_eq_zero_of_not_dvd no2,zero_add,add_zero] using vals.symm

private lemma split_at_small_odd_binary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (six : n≠6)
    (a : n.factorization 2=1 ∨ n.factorization 2=3 ∨ n.factorization 2=5) :
    3∈splitOddPrimes n ∨ 5∈splitOddPrimes n ∨ 11∈splitOddPrimes n := by
  classical
  have two := all_even_binary h
  by_cases split : 3∈splitOddPrimes n
  · exact Or.inl split
  right
  have t3 := sole_shift_valuation (q:=3) h two (by decide) (by decide)
  rcases a with a|a|a
  · have e : n.factorization 3=1 := by
      have val := t3 (by norm_num [comp,a]) split
      exact val.trans (by rw [show comp n 2=2^n.factorization 2 from rfl,a]; decide +kernel)
    have m3 : 3∈oddBases n := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,
      ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩⟩
    exfalso
    apply six
    apply at_most_one_odd h
    by_contra! many
    have clash := even_fails h m3 many (by norm_num [halfRow,comp,e])
    obtain ⟨_,bad⟩ := Finset.mem_filter.mp clash
    have half : halfRow n 3=2 := by norm_num [halfRow,comp,e]
    have nx : 2∣n/2 := by
      rw [half] at bad
      exact Nat.prime_two.dvd_iff_not_coprime.mpr bad
    have dv : 2^2∣n := by
      simpa only [pow_two,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors two)] using
        Nat.mul_dvd_mul (dvd_refl 2) nx
    have be := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp dv
    omega
  · have e : n.factorization 3=2 := by
      have val := t3 (by norm_num [comp,a]) split
      exact val.trans (by rw [show comp n 2=2^n.factorization 2 from rfl,a]; decide +kernel)
    have m3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
      ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
    by_cases f : 5∈splitOddPrimes n
    · exact Or.inl f
    exfalso
    have v5 := sole_shift_valuation (q:=5) h m3 (by decide) (by decide) (by norm_num [comp,e]) f
    have e5 : n.factorization 5=1 := v5.trans (by rw [show comp n 3=3^n.factorization 3 from rfl,e]; decide +kernel)
    have m5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
      ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
    exact split (split_from_distinct_shifts h two m5 (by decide) (by decide) (by decide)
      (by norm_num [comp,a]) (by norm_num [comp,e5]))
  · by_cases e : 11∈splitOddPrimes n
    · exact Or.inr e
    exfalso
    have v := sole_shift_valuation (q:=11) h two (by decide) (by decide) (by norm_num [comp,a]) e
    have v11 : n.factorization 11=1 := v.trans (by rw [show comp n 2=2^n.factorization 2 from rfl,a]; decide +kernel)
    have m : 11∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
      ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
    exact split (split_from_distinct_shifts h two m (by decide) (by decide) (by decide)
      (by norm_num [comp,a]) (by norm_num [comp,v11]))

/-- For every unitary perfect number other than six with odd binary exponent,
odd primes dividing at least two shifts have absolute reciprocal mass. -/
theorem odd_binary_split_prime_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (six : n≠6) (ao : Odd (n.factorization 2)) :
    (17:ℚ)/1553 ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  by_cases hi : 7≤n.factorization 2
  · have bp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hi
    have mb : (17:ℚ)/1536+21/512 ≤ (1-8/(2:ℚ)^n.factorization 2)/18 := by
      have z : (8:ℚ)/2^n.factorization 2 ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by norm_num at bp; linarith)
      linarith
    rw [show (17:ℚ)/1553=(17/1536)/(1+17/1536) by norm_num]
    apply split_mass_from_terminals h (((terminalRows n).erase 3).erase 7) (Finset.erase_subset ..) _ _ (by norm_num)
      (mb.trans (odd_terminal_mass_away_three_seven h (by omega) ao))
    intro p pm val
    exact Finset.ne_of_mem_erase pm (prime_base_of_factor
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase pm))).1
      (by decide : Nat.Prime 7) val (by decide)).symm
  · have rem := Nat.odd_iff.mp ao
    obtain m|m|m := split_at_small_odd_binary h six (by omega)
    all_goals
      apply le_trans _ (Finset.single_le_sum (f:=fun q : ℕ => 1/(q:ℚ)) (fun _ _ => by positivity) m)
      norm_num

theorem odd_binary_no_split_iff_six (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Odd (n.factorization 2) ∧ splitOddPrimes n=∅) ↔ n=6 := by
  constructor
  · rintro ⟨h,ao,empty⟩
    by_contra ne
    have low := odd_binary_split_prime_mass h ne ao
    rw [empty,Finset.sum_empty] at low
    norm_num at low
  · rintro rfl
    exact ⟨Erdos1052.isUnitaryPerfect_6,by decide +kernel,by decide +kernel⟩

/-- If only one odd prime splits and the binary exponent is odd, that
prime is at most 89. Its multiplicity in n is unrestricted. -/
theorem sole_split_prime_le_eighty_nine {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (six : n≠6) (ao : Odd (n.factorization 2)) (single : splitOddPrimes n={q}) : q≤89 := by
  have m : q∈splitOddPrimes n := single ▸ Finset.mem_singleton_self _
  have pr := (mem_split_iff_two_shifts h).mp m |>.1
  have low := odd_binary_split_prime_mass h six ao
  rw [single,Finset.sum_singleton] at low
  have pos : (0:ℚ)<q := by exact_mod_cast pr.pos
  have ar := (le_div_iff₀ pos).mp low
  have bound : q<92 := by
    have cap : (q:ℚ)<92 := by linarith
    exact_mod_cast cap
  have x : q≠90 := fun e => (by decide : ¬Nat.Prime 90) (e ▸ pr)
  have y : q≠91 := fun e => (by decide : ¬Nat.Prime 91) (e ▸ pr)
  omega

/-- The odd-exponent estimate stated directly in terms of the prime divisors
of pairs of distinct factors of the unitary divisor sum. -/
theorem odd_binary_two_source_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (six : n≠6) (ao : Odd (n.factorization 2)) :
    (17:ℚ)/1553 ≤ ∑q∈(n.primeFactors.erase 2).filter (fun q =>
      ∃r∈n.primeFactors,∃s∈n.primeFactors,r≠s ∧ q∣r^n.factorization r+1 ∧ q∣s^n.factorization s+1),
      1/(q:ℚ) := by
  classical
  convert odd_binary_split_prime_mass h six ao using 1
  congr 1
  ext q
  constructor
  · intro m
    obtain ⟨om,src⟩ := Finset.mem_filter.mp m
    exact (mem_split_iff_two_shifts h).mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp om).2,
      (Finset.mem_erase.mp om).1,src⟩
  · intro m
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,((mem_split_iff_two_shifts h).mp m).2.2⟩

/-- When 3 does not occur to exponent one, a larger reciprocal mass of
split odd primes is forced, independently of the parity of the binary exponent. -/
theorem missing_simple_three_split_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (three : n.factorization 3≠1) :
    (15:ℚ)/527 ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  let P := oddBases n
  let D := terminalRows n
  let T := (D.erase 3).erase 7
  let w := fun p => unitWeight (comp n p)
  let v := fun p => endpointWeight (comp n p)
  have sub : D⊆P := Finset.filter_subset ..
  have all' := endpoint_product_on_closed_rows h P D (fun _ m => m) sub (terminal_cover n)
  change (∏p∈D,v p) ≤ ∏p∈P,w p at all'
  have vn (p) (pm : p∈D) : 0≤v p := endpoint_nonneg h (sub pm)
  have c3 := weight_after_erase D v 3 (4/5) vn (by norm_num) (by
    intro pm
    have e := (by decide : Nat.Prime 3).factorization_pos_of_dvd h.2.ne'
      (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (sub pm)).2)
    have le := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2 ≤ n.factorization 3)
    have big : (9:ℚ)≤comp n 3 := by exact_mod_cast le
    dsimp [v,endpointWeight]; apply (le_div_iff₀ (by positivity)).mpr; linarith)
  have c7 := weight_after_erase (D.erase 3) v 7 (3/4) (fun _ m => vn _ (Finset.mem_of_mem_erase m)) (by norm_num)
    (fun m => endpoint_at_seven h (sub (Finset.mem_of_mem_erase m)))
  have loss := product_loss T (comp n) (fun p m =>
    (component_data h.2.ne' (sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase m)))).1)
  have bound : (3:ℚ)/5*(1-2*(∑p∈T,1/((comp n p:ℚ)+1))) ≤ ∏p∈P,w p := by
    change (3:ℚ)/4*(∏p∈T,v p)≤_ at c7
    change _ ≤ ∏p∈T,v p at loss
    linarith only [c3,c7,all',loss]
  rw [show (∏p∈P,w p)=((1:ℚ)+1/(2:ℚ)^n.factorization 2)/2 from
    odd_inverse_abundancy h (two_odd_components h (by omega)).1] at bound
  have bp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have b : (1:ℚ)/2^n.factorization 2 ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) (by norm_num at bp; exact bp)
  rw [show (15:ℚ)/527=(15/512)/(1+15/512) by norm_num]
  apply split_mass_from_terminals h T (Finset.erase_subset ..) _ _ (by norm_num) (by linarith)
  intro p pm val
  exact Finset.ne_of_mem_erase pm (prime_base_of_factor
    (sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase pm))) (by decide : Nat.Prime 7) val (by decide)).symm

private lemma half_of_odd_dvd {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p∈oddBases n)
    (pr : q.Prime) (q2 : q≠2) (dv : q∣comp n p+1) : q∣halfRow n p := by
  have eq : comp n p+1=2*halfRow n p := by
    have od := Nat.odd_iff.mp (component_data h.2.ne' pm).2
    dsimp only [halfRow]; omega
  exact (pr.dvd_mul.mp (eq ▸ dv)).resolve_left (fun d => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))

private lemma forbidden_child {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pm : p∈oddBases n)
    (pr : q.Prime) (co : q∣n/halfRow n p) : ¬comp n q∣halfRow n p :=
  fun dv => Nat.not_dvd_ordCompl pr h.2.ne' (co.trans (Nat.div_dvd_div_left (half_dvd h pm) dv))

/-- Removing a seed component of size at least 41 that supplies the full 3
still leaves enough terminal mass to force a positive sum on split targets. -/
private theorem mass_with_seed_supplier {n j : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 8≤n.factorization 2)
    (jm : j∈oddBases n) (seed : j∣2^n.factorization 2+1) (source : 3∣comp n j+1)
    (large : 41≤comp n j) (three : n.factorization 3=1) :
    (121:ℚ)/63097 ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  let P := oddBases n
  let S := (P.erase 3).erase j
  let D := (terminalRows n).erase 3
  let T := D.erase 7
  let w := fun p => unitWeight (comp n p)
  let v := fun p => endpointWeight (comp n p)
  have two := (two_odd_components h (by omega)).1
  have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp jm).2
  have m3 : 3∈P := Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,
    ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩⟩
  have whole : comp n 3∣halfRow n j := by
    simpa [comp,three] using half_of_odd_dvd h jm (by decide : Nat.Prime 3) (by decide) source
  have jfree : j∉terminalRows n := fun m => (Finset.mem_filter.mp m).2 3 m3 whole
  have ds : D⊆S := fun p pm => Finset.mem_erase.mpr ⟨fun e => jfree (e ▸ Finset.mem_of_mem_erase pm),
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase pm,(Finset.mem_filter.mp (Finset.mem_of_mem_erase pm)).1⟩⟩
  have sub : S⊆P := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have closed (p) (pm : p∈S) (miss : p∉D) : ∃q∈S,comp n q∣halfRow n p := by
    have pb := sub pm
    have p3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase pm)
    have nterm := fun t => miss (Finset.mem_erase.mpr ⟨p3,t⟩)
    obtain ⟨q,qm,dv⟩ := terminal_cover n p pb nterm
    have a : q≠3 := fun e => forbidden_child h pb (by decide : Nat.Prime 3)
      (source.trans (other_row_dvd h pb (Finset.mem_erase.mp jm).2 (Finset.ne_of_mem_erase pm).symm)) (e ▸ dv)
    have b : q≠j := fun e => forbidden_child h pb pr
      (seed.trans (other_row_dvd h pb two (Finset.mem_erase.mp pb).1.symm)) (e ▸ dv)
    exact ⟨q,Finset.mem_erase.mpr ⟨b,Finset.mem_erase.mpr ⟨a,qm⟩⟩,dv⟩
  have all := endpoint_product_on_closed_rows h S D sub ds closed
  change (∏p∈D,v p) ≤ ∏p∈S,w p at all
  have s7 := weight_after_erase D v 7 (3/4) (fun _ m => endpoint_nonneg h (sub (ds m))) (by norm_num)
    (fun m => endpoint_at_seven h (sub (ds m)))
  have s3 := weight_after_erase P w 3 (3/4) (fun _ _ => by dsimp [w,unitWeight]; positivity) (by norm_num)
    (fun _ => by norm_num [w,unitWeight,comp,three])
  have sj := weight_after_erase (P.erase 3) w j (41/42) (fun _ _ => by dsimp [w,unitWeight]; positivity) (by norm_num)
    (fun _ => by
      have y : (41:ℚ)≤comp n j := by exact_mod_cast large
      dsimp [w,unitWeight]; apply (le_div_iff₀ (by positivity)).mpr; linarith)
  have loss := product_loss T (comp n) (fun p m => (component_data h.2.ne' (sub (ds (Finset.mem_of_mem_erase m)))).1)
  change (3:ℚ)/4*(∏p∈T,v p)≤_ at s7
  change (41:ℚ)/42*(∏p∈S,w p)≤_ at sj
  change _≤∏p∈T,v p at loss
  have ub : (∏p∈P,w p) ≤ (257:ℚ)/512 := by
    rw [show (∏p∈P,w p)=((1:ℚ)+1/(2:ℚ)^n.factorization 2)/2 from odd_inverse_abundancy h two]
    have bp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have b : (1:ℚ)/2^n.factorization 2 ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) (by norm_num at bp; exact bp)
    linarith
  rw [show (121:ℚ)/63097=(121/62976)/(1+121/62976) by norm_num]
  apply split_mass_from_terminals h T (Finset.erase_subset ..) _ _ (by norm_num)
    (by linarith only [s3,sj,s7,loss,all,ub])
  intro p pm val
  exact Finset.ne_of_mem_erase pm (prime_base_of_factor (sub (ds (Finset.mem_of_mem_erase pm)))
    (by decide : Nat.Prime 7) val (by decide)).symm

private lemma prime_power_residue_two (s : ℕ) (residue : s%3=2) :
    ∃ q∈s.primeFactors, (q^s.factorization q)%3=2 := by
  classical
  have sp : 0<s := by omega
  by_contra! neg
  have one (q) (qm : q∈s.primeFactors) : q^s.factorization q ≡ 1 [MOD 3] := by
    have z : ¬3∣q^s.factorization q := fun d => (by omega : ¬3∣s) (d.trans (Nat.ordProj_dvd s q))
    have nd := neg q qm
    change (q^s.factorization q)%3≠2 at nd
    change (q^s.factorization q)%3=1
    omega
  have eq := Nat.ModEq.prod one
  change (∏q∈s.primeFactors,q^s.factorization q) ≡ (∏_q∈s.primeFactors,1) [MOD 3] at eq
  rw [←Nat.prod_primeFactors_pow_factorization sp.ne',Finset.prod_const_one] at eq
  change s%3=1 at eq
  omega

private lemma residue_two_seed_power (a : ℕ) (four : 4∣a) :
    ∃ q∈(2^a+1).primeFactors, (q^(2^a+1).factorization q)%3=2 := by
  classical
  let s := 2^a+1
  obtain ⟨k,hk⟩ := four
  have residue : s%3=2 := by
    have eq : 2^a ≡ 1 [MOD 3] := by
      rw [hk,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^4 ≡ 1 [MOD 3] by decide).pow k
    change 2^a%3=1 at eq
    dsimp [s]; omega
  exact prime_power_residue_two s residue

/-- If the exponent of two is a multiple of four and at least eight, the
binary shift itself contains a split prime, or the odd split targets
have uniformly positive reciprocal mass. -/
theorem four_dvd_binary_split_alternative {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 8≤n.factorization 2) (four : 4∣n.factorization 2) :
    (∃q∈splitOddPrimes n,q∣2^n.factorization 2+1) ∨ (121:ℚ)/63097 ≤ ∑q∈splitOddPrimes n,1/(q:ℚ) := by
  classical
  by_cases hit : ∃q∈splitOddPrimes n,q∣2^n.factorization 2+1
  · exact Or.inl hit
  right
  by_cases three : n.factorization 3=1
  swap
  · exact (by norm_num : (121:ℚ)/63097 ≤ 15/527).trans (missing_simple_three_split_mass h (by omega) three)
  obtain ⟨q,qm,res⟩ := residue_two_seed_power (n.factorization 2) four
  have qd := Nat.dvd_of_mem_primeFactors qm
  have pr := Nat.prime_of_mem_primeFactors qm
  have two := (two_odd_components h (by omega)).1
  have q2 : q≠2 := by
    intro eq; subst q
    have ev : 2∣2^n.factorization 2 := dvd_pow_self _ (by omega)
    omega
  have val := sole_shift_valuation (r:=2) h two pr q2 qd (fun m => hit ⟨q,m,qd⟩)
  change n.factorization q=(2^n.factorization 2+1).factorization q at val
  have src : (comp n q)%3=2 := by simpa [comp,val] using res
  have ep : 0<n.factorization q := val ▸ pr.factorization_pos_of_dvd (by positivity) qd
  have om : q∈oddBases n := Finset.mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr
    ⟨pr,(pr.dvd_iff_one_le_factorization h.2.ne').mpr ep,h.2.ne'⟩⟩
  have qy := Nat.dvd_ordProj_of_dvd h.2.ne' pr (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp om).2)
  change q∣comp n q at qy
  have big : 41≤comp n q := by
    by_contra! small
    have yp := (component_data h.2.ne' om).1
    have od := Nat.odd_iff.mp (component_data h.2.ne' om).2
    have qp := pr.pos
    have qsmall := Nat.le_of_dvd (by omega : 0<comp n q) qy
    obtain ⟨k,hk⟩ := four
    let z := 2^k
    have dv : q∣z^4+1 := by dsimp [z]; rw [←pow_mul,Nat.mul_comm k 4,←hk]; exact qd
    have zm := ((Nat.mod_modEq z q).pow 4).add_right 1
    have zr := (zm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
    have table : ∀(y q u : Fin 41), y.val%2=1 → y.val%3=2 → q.val.Prime →
        q.val∣y.val → (u.val^4+1)%q.val=0 → y.val=17 := by decide +kernel
    have y17 : comp n q=17 := table ⟨comp n q,small⟩ ⟨q,by omega⟩
      ⟨z%q,(Nat.mod_lt _ qp).trans_le (by omega)⟩ od src pr qy (by simpa only [Nat.ModEq, Nat.zero_mod] using zr)
    have hd := half_dvd h om
    have eq : halfRow n q=9 := by simp [halfRow,y17]
    rw [eq] at hd
    have d := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp (show 3^2∣n from hd)
    omega
  exact mass_with_seed_supplier h ha om qd (by omega) big three

/-- On the branch where no odd prime splits, sufficiently large binary
exponents must be 2 modulo 4, and 3 and 7 both occur exactly once. -/
theorem no_split_binary_residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 5≤n.factorization 2) (empty : splitOddPrimes n=∅) :
    n.factorization 2%4=2 ∧ n.factorization 3=1 ∧ n.factorization 7=1 := by
  have a : ¬Odd (n.factorization 2) ∧ n.factorization 7=1 := by
    by_contra! ne
    have branch : Odd (n.factorization 2) ∨ n.factorization 7≠1 := by tauto
    have low := odd_binary_or_missing_seven_split_mass h ha branch
    rw [empty,Finset.sum_empty] at low; norm_num at low
  have b : n.factorization 3=1 := by
    by_contra miss
    have low := missing_simple_three_split_mass h ha miss
    rw [empty,Finset.sum_empty] at low; norm_num at low
  have c : ¬4∣n.factorization 2 := by
    intro f
    rcases four_dvd_binary_split_alternative h (by omega) f with ⟨q,m,_⟩|low
    · simp [empty] at m
    · rw [empty,Finset.sum_empty] at low; norm_num at low
  have odd := Nat.odd_iff.not.mp a.1
  exact ⟨by omega,b,a.2⟩

/-- If the only shared prime is 2 modulo 3, the mixed terminal shifts outside
base 3 omit 2q. This rules out every such q at least 53. -/
theorem sole_split_residue_two_lt_fifty_three {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (single : splitOddPrimes n={q}) (res : q%3=2) : q<53 := by
  classical
  by_contra! big
  have qm : q∈splitOddPrimes n := single ▸ Finset.mem_singleton_self _
  have qp := ((mem_split_iff_two_shifts h).mp qm).1
  have qo := qp.odd_of_ne_two (by omega)
  have hi : 7≤n.factorization 2 := by
    by_contra! small
    have six : n≠6 := by
      rintro rfl
      rw [show splitOddPrimes 6=∅ by decide +kernel] at qm
      exact Finset.notMem_empty q qm
    have odd := Nat.odd_iff.mp ao
    obtain m|m|m := split_at_small_odd_binary h six (by omega)
    all_goals simp only [single,Finset.mem_singleton] at m; omega
  have bp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hi
  have mb : (17:ℚ)/1536+21/512 ≤ (1-8/(2:ℚ)^n.factorization 2)/18 := by
    have z : (8:ℚ)/2^n.factorization 2 ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by norm_num at bp; linarith)
    linarith
  let T := ((terminalRows n).erase 3).erase 7
  have m7 (p : ℕ) (pm : p∈T) : comp n p≠7 := fun val =>
    Finset.ne_of_mem_erase pm (prime_base_of_factor
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase pm))).1
      (by decide : Nat.Prime 7) val (by decide)).symm
  obtain ⟨A,lb,adm,mix,shape⟩ := terminal_mixed_family h T (Finset.erase_subset ..) m7 (17/1536)
    (mb.trans (odd_terminal_mass_away_three_seven h (by omega) ao))
  have absent : 2*q∉A := by
    intro mem
    obtain ⟨p,pm,eq⟩ := shape _ mem
    have div : 3∣comp n p := by omega
    have pd := Nat.prime_three.dvd_of_dvd_pow div
    have pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase pm))).1).2
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase pm) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp pd).symm
  let B := insert (2*q) A
  have ch := mixed_shift_bound (max (2*q) (n+1)) {q} B (by simpa using qo) (by
    intro x xm
    rcases Finset.mem_insert.mp xm with rfl|m
    · refine ⟨by positivity,le_max_left ..,dvd_mul_right ..,?_⟩
      intro r rm r2
      have rp := Nat.prime_of_mem_primeFactors rm
      have dv := rp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors rm)
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp qp).mp
        (dv.resolve_left fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)))
    · obtain ⟨xp,xn,xe,f⟩ := adm x m
      exact ⟨xp,xn.trans (le_max_right ..),xe,by simpa only [←single] using f⟩) (by
    intro x xm
    rcases Finset.mem_insert.mp xm with rfl|m
    · exact ⟨q,Finset.mem_singleton_self _,dvd_mul_left ..⟩
    · simpa only [←single] using mix x m)
  have qb : (53:ℚ)≤q := by exact_mod_cast big
  have qpos : (0:ℚ)<q := by linarith
  simp only [Finset.sum_singleton,recipNat] at ch
  rcases ch with c|c
  · have prod := (le_div_iff₀ qpos).mp (by simpa only [one_div, inv_mul_eq_div] using c :
        (∑x∈B,1/(x:ℚ)) ≤ (1+∑x∈B,1/(x:ℚ))/(q:ℚ))
    have up : (q-1:ℚ)*(∑x∈B,1/(x:ℚ))≤1 := by linarith
    have sumB : (∑x∈B,1/(x:ℚ))=1/(2*(q:ℚ))+∑x∈A,recipNat x := by
      dsimp only [B]; rw [Finset.sum_insert absent]; simp [recipNat]
    have inc := mul_le_mul_of_nonneg_left lb (by linarith : 0≤(q:ℚ)-1)
    have part : (q-1:ℚ)*(1/(2*q))≥(26:ℚ)/53 := by
      rw [mul_one_div,ge_iff_le,le_div_iff₀ (by positivity)]; linarith
    rw [sumB,mul_add] at up
    linarith
  · have := (le_div_iff₀ qpos).mp c
    linarith


private lemma base_residue_two {s p : ℕ} (res : s%3=2) (ps : p∣s)
    (pv : (p^s.factorization p)%3=2) : p%3=2 := by
  by_contra ne
  have no : ¬3∣s := by omega
  have pr : p%3=1 := by
    have nd : ¬3∣p := fun d => no (d.trans ps)
    omega
  have eq := (show p ≡ 1 [MOD 3] from pr).pow (s.factorization p)
  simp only [one_pow] at eq
  change _%3=1 at eq
  omega

/- The quotient congruence and order calculation are adapted from the
fixed-core R2.H2.R5 reduction, in turn crediting @adammcarter for the
cyclotomic residue argument. The selected prime here has odd valuation. -/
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

private theorem plus_dvd_iff_neg_two_pow {q s : ℕ} (hs : Odd s) :
    q ∣ (2 : ℕ) ^ s + 1 ↔ (-2 : ZMod q) ^ s = 1 := by
  rw [hs.neg_pow (2 : ZMod q)]
  constructor
  · intro hd
    have hz : (2 : ZMod q) ^ s + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ q).mpr hd
    linear_combination -hz
  · intro hz
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    linear_combination -hz

private theorem base_prime_not_dvd {l : ℕ} (hl : l.Prime) (hl3 : l ≠ 3) (j : ℕ) :
    ¬l ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
  let : Fact l.Prime := ⟨hl⟩
  intro hd
  have hz : (2 : ZMod l) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      ZMod.pow_card_pow] using (ZMod.natCast_eq_zero_iff _ l).mpr hd
  have hthree : ((3 : ℕ) : ZMod l) = 0 := by
    push_cast
    linear_combination hz
  exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 l).mp hthree))

private theorem seed_ascent_prime_power {l : ℕ} (hl : l.Prime) (hl6 : l%6=5) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q%6=5 ∧ l^(j+1)<q ∧ q∣2^(l^(j+1))+1 ∧
      (q^(2^(l^(j+1))+1).factorization q)%3=2 ∧ orderOf (-2 : ZMod q)=l^(j+1) := by
  let : Fact l.Prime := ⟨hl⟩
  have hlo : Odd l := Nat.odd_iff.mpr (by omega)
  have ho : Odd (l ^ j) := hlo.pow
  have hos : Odd (l ^ (j + 1)) := hlo.pow
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 2 ^ (l ^ j)) hlo
  have hprod : (2 : ℕ) ^ (l ^ (j + 1)) + 1 = (2 ^ (l ^ j) + 1) * Q := by
    rw [pow_succ l j, pow_mul]
    exact (Nat.add_comm _ _).trans hQ
  have h3low : 3 ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
    simpa only [one_pow] using (Odd.nat_add_dvd_pow_add_pow 2 1 ho)
  have hQ3 : Q % 3 = l % 3 := Nat.ModEq.of_dvd h3low hmod
  have rQ : Q%3=2 := by omega
  obtain ⟨q,qm,power⟩ := prime_power_residue_two Q rQ
  have hq := Nat.prime_of_mem_primeFactors qm
  have hqQ := Nat.dvd_of_mem_primeFactors qm
  have hq3 := base_residue_two rQ hqQ power
  have hupp : q ∣ (2 : ℕ) ^ (l ^ (j + 1)) + 1 := by
    rw [hprod]
    exact hqQ.mul_left _
  have hnotlow : ¬q ∣ (2 : ℕ) ^ (l ^ j) + 1 := by
    intro hlow
    have ht : Q % q = l % q := Nat.ModEq.of_dvd hlow hmod
    have hdiv : q ∣ l := Nat.dvd_of_mod_eq_zero (ht.symm.trans (Nat.mod_eq_zero_of_dvd hqQ))
    have hmatch := (Nat.prime_dvd_prime_iff_eq hq hl).mp hdiv
    exact base_prime_not_dvd hl (by omega) (j + 1) (hmatch ▸ hupp)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have he : 2 ∣ (2 : ℕ) ^ (l ^ (j + 1)) := dvd_pow_self 2 (pow_ne_zero _ hl.ne_zero)
    exact absurd ((Nat.dvd_add_right he).mp hupp) (by decide)
  let : Fact q.Prime := ⟨hq⟩
  have hn : orderOf (-2 : ZMod q) = l ^ (j + 1) :=
    orderOf_eq_prime_pow (fun h => hnotlow ((plus_dvd_iff_neg_two_pow ho).mpr h))
      ((plus_dvd_iff_neg_two_pow hos).mp hupp)
  have no0 : (-2 : ZMod q)≠0 := by
    rw [neg_ne_zero]
    exact fun z => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp z))
  have dv := ZMod.orderOf_dvd_card_sub_one no0
  rw [hn] at dv
  have bound := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) dv
  have val : (2^(l^(j+1))+1).factorization q=Q.factorization q := by
    rw [hprod,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnotlow,zero_add]
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  exact ⟨q,hq,by omega,by omega,hupp,val ▸ power,hn⟩

private lemma split_or_exponent_dvd {n d p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (da : d∣n.factorization 2)
    (pp : p.Prime) (p2 : p≠2) (pd : p∣2^d+1) (pr : (p^(2^d+1).factorization p)%3=2)
    (no3 : 3∉splitOddPrimes n) : p∣n.factorization 2 ∨ p∈splitOddPrimes n := by
  by_contra! bad
  obtain ⟨k,hk⟩ := da
  have ko : Odd k := Nat.Odd.of_mul_right (hk ▸ ao)
  have pk : ¬p∣k := fun div => bad.1 (hk ▸ div.mul_left d)
  have cop : ¬p∣2^d := fun div => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow div))
  let : Fact p.Prime := ⟨pp⟩
  have v := padicValNat.pow_add_pow (pp.odd_of_ne_two p2) pd cop ko
  simp only [one_pow,←pow_mul,←hk,←Nat.factorization_def _ pp,Nat.factorization_eq_zero_of_not_dvd pk,add_zero] at v
  have up : p∣2^n.factorization 2+1 := by
    rw [hk,pow_mul]
    exact pd.trans (by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^d) 1)
  have two := all_even_binary h
  have val := sole_shift_valuation (r:=2) h two pp p2 up bad.2
  change n.factorization p=(2^n.factorization 2+1).factorization p at val
  have r : (comp n p)%3=2 := by simpa only [comp,val,v] using pr
  have ep := pp.factorization_pos_of_dvd (by positivity : 2^n.factorization 2+1≠0) up
  have pm := Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_iff_one_le_factorization h.2.ne').mpr (by omega),h.2.ne'⟩
  exact no3 (split_from_distinct_shifts h two pm (Ne.symm p2) Nat.prime_three (by decide)
    (by simpa only [comp,one_pow] using ao.nat_add_dvd_pow_add_pow 2 1) (by omega))

private theorem prime_power_split_or_dvd {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (no3 : 3∉splitOddPrimes n)
    (hl : l.Prime) (hr : l%6=5) (j : ℕ) (dv : l^(j+1)∣n.factorization 2) :
    ∃ p : ℕ, p.Prime ∧ p%6=5 ∧ l^(j+1)<p ∧ p∣2^(l^(j+1))+1 ∧
      orderOf (-2 : ZMod p)=l^(j+1) ∧ (p∣n.factorization 2 ∨ p∈splitOddPrimes n) := by
  obtain ⟨p,pp,pr,up,pd,pv,ord⟩ := seed_ascent_prime_power hl hr j
  exact ⟨p,pp,pr,up,pd,ord,split_or_exponent_dvd h ao dv pp (by omega) pd pv no3⟩

/-- With odd binary exponent and 3 supplied by a single shift, each prime
divisor of that exponent congruent to 5 modulo 6 forces a larger prime of the
same class, either in the exponent or among the shared primes of the seed. -/
theorem odd_binary_prime_ascent {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (no3 : 3∉splitOddPrimes n)
    (hl : l.Prime) (hr : l%6=5) (dv : l∣n.factorization 2) :
    ∃ p : ℕ, p.Prime ∧ p%6=5 ∧ l<p ∧ p∣2^l+1 ∧
      (p∣n.factorization 2 ∨ p∈splitOddPrimes n) := by
  have seed := prime_power_split_or_dvd h ao no3 hl hr 0 (by simpa using dv)
  simp only [zero_add,pow_one] at seed
  obtain ⟨p,pp,pr,up,pd,_,alt⟩ := seed
  exact ⟨p,pp,pr,up,pd,alt⟩


private lemma seed_dvd_of_odd_multiple {a d p : ℕ} (ao : Odd a) (da : d∣a) (pd : p∣2^d+1) :
    p∣2^a+1 := by
  obtain ⟨k,rfl⟩ := da
  rw [pow_mul]
  exact pd.trans (by simpa only [one_pow] using (Nat.Odd.of_mul_right ao).nat_add_dvd_pow_add_pow (2^d) 1)

/-- A prime of the exponent that is 5 modulo 6 forces a larger shared prime
in the binary shift, outside the exponent. The intermediate exponent divisor
r records where the ascent terminates. -/
theorem odd_binary_shared_seed_above {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (no3 : 3∉splitOddPrimes n)
    (hl : l.Prime) (hr : l%6=5) (dv : l∣n.factorization 2) :
    ∃ r : ℕ, l≤r ∧ r.Prime ∧ r%6=5 ∧ r∣n.factorization 2 ∧
      ∃ p∈splitOddPrimes n, p.Prime ∧ p%6=5 ∧ r<p ∧ p∣2^r+1 ∧
        p∣2^n.factorization 2+1 ∧ ¬p∣n.factorization 2 := by
  classical
  let a := n.factorization 2
  let P := a.primeFactors.filter (fun r => r%6=5)
  have az : a≠0 := ao.pos.ne'
  have lm : l∈P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,dv,az⟩,hr⟩
  let L := P.max' ⟨l,lm⟩
  have m : L∈P := P.max'_mem _
  obtain ⟨mf,mr⟩ := Finset.mem_filter.mp m
  obtain ⟨p,pp,r,up,pd,alt⟩ := odd_binary_prime_ascent h ao no3 (Nat.prime_of_mem_primeFactors mf) mr (Nat.dvd_of_mem_primeFactors mf)
  have no (k : ℕ) (kp : k.Prime) (kr : k%6=5) (big : L<k) : ¬k∣a := by
    intro ka
    have km : k∈P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨kp,ka,az⟩,kr⟩
    exact (not_lt_of_ge (P.le_max' k km)) big
  have outside := no p pp r up
  have ld := Nat.dvd_of_mem_primeFactors mf
  refine ⟨L,P.le_max' l lm,Nat.prime_of_mem_primeFactors mf,mr,ld,p,alt.resolve_left outside,
    pp,r,up,pd,?_,outside⟩
  exact seed_dvd_of_odd_multiple ao ld pd

/-- Every positive power of a prime congruent to 5 modulo 6 dividing the
odd binary exponent lies below a shared prime divisor of the binary shift.
The shared prime is 5 modulo 6 and does not divide the exponent. -/
theorem shared_seed_above_exponent_prime_power {n l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (no3 : 3∉splitOddPrimes n)
    (hl : l.Prime) (hr : l%6=5) (j : ℕ) (dv : l^(j+1)∣n.factorization 2) :
    ∃ p∈splitOddPrimes n, l^(j+1)<p ∧ p%6=5 ∧ p∣2^n.factorization 2+1 ∧ ¬p∣n.factorization 2 := by
  obtain ⟨p,pp,pr,up,pd,_,alt⟩ := prime_power_split_or_dvd h ao no3 hl hr j dv
  by_cases inside : p∣n.factorization 2
  · obtain ⟨r,le,_,_,_,q,m,_,res,gt,_,seed,outside⟩ := odd_binary_shared_seed_above h ao no3 pp pr inside
    exact ⟨q,m,lt_trans (lt_of_lt_of_le up le) gt,res,seed,outside⟩
  · exact ⟨p,alt.resolve_left inside,up,pr,seed_dvd_of_odd_multiple ao dv pd,inside⟩

/-- If 3 is unshared and exactly one odd prime is shared, the only possible
prime factor of the odd binary exponent congruent to 5 modulo 6 is 5. Its
presence forces the shared prime to equal 11 and its own multiplicity to be one. -/
theorem sole_split_odd_binary_exponent_sieve {n q l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (single : splitOddPrimes n={q}) (q3 : q≠3)
    (hl : l.Prime) (hr : l%6=5) (dv : l∣n.factorization 2) :
    l=5 ∧ q=11 ∧ ¬25∣n.factorization 2 := by
  classical
  have no3 : 3∉splitOddPrimes n := by simpa only [single,Finset.mem_singleton] using Ne.symm q3
  obtain ⟨L,le,Lp,mr,_,p,pq,pp,r,up,pd,_,_⟩ := odd_binary_shared_seed_above h ao no3 hl hr dv
  have eq : p=q := Finset.mem_singleton.mp (single ▸ pq)
  subst p
  have cap := sole_split_residue_two_lt_fifty_three h ao single (by omega)
  have table : ∀ (i j : Fin 53), i.val.Prime → i.val%6=5 → j.val.Prime →
      j.val%6=5 → i.val<j.val → j.val∣2^i.val+1 → i.val=5 ∧ j.val=11 := by decide +kernel
  obtain ⟨L5,q11⟩ := table ⟨L,by omega⟩ ⟨q,cap⟩ Lp mr pp r up pd
  change L=5 at L5
  change q=11 at q11
  refine ⟨by omega,q11,?_⟩
  intro square
  obtain ⟨p,m,gt,_⟩ := shared_seed_above_exponent_prime_power h ao no3
    (by decide : Nat.Prime 5) (by decide) 1 (by simpa using square)
  simp only [single,Finset.mem_singleton] at m
  norm_num at gt
  omega

/-- For an exponent congruent to 5 modulo 6 the conclusion can be applied
without specifying a prime factor of the exponent. -/
theorem binary_five_mod_six_split_alternative {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : n.factorization 2%6=5) :
    3∈splitOddPrimes n ∨ 2≤(splitOddPrimes n).card ∨
      (splitOddPrimes n={11} ∧ 5∣n.factorization 2 ∧ ¬25∣n.factorization 2) := by
  by_cases no3 : 3∈splitOddPrimes n
  · exact Or.inl no3
  right
  by_cases many : 2≤(splitOddPrimes n).card
  · exact Or.inl many
  right
  have ao : Odd (n.factorization 2) := Nat.odd_iff.mpr (by omega)
  have res : n.factorization 2%3=2 := by omega
  obtain ⟨l,lm,lv⟩ := prime_power_residue_two _ res
  have ld := Nat.dvd_of_mem_primeFactors lm
  have lp := Nat.prime_of_mem_primeFactors lm
  have lo := Nat.odd_iff.mp (ao.of_dvd_nat ld)
  have l3 := base_residue_two res ld lv
  have l6 : l%6=5 := by omega
  obtain ⟨_,_,_,_,_,p,pm,_⟩ := odd_binary_shared_seed_above h ao no3 lp l6 ld
  have pos := Finset.card_pos.mpr (show (splitOddPrimes n).Nonempty from ⟨p,pm⟩)
  obtain ⟨q,one⟩ := Finset.card_eq_one.mp (show (splitOddPrimes n).card=1 by omega)
  have q3 : q≠3 := fun eq => no3 (by simp [one,eq])
  obtain ⟨rfl,rfl,sq⟩ := sole_split_odd_binary_exponent_sieve h ao one q3 lp l6 ld
  exact ⟨one,ld,sq⟩


/-- Count shared primes in the binary shift, outside the odd exponent itself.
Each extra copy of an exponent prime that is 5 modulo 6 forces another
distinct such shared prime, in addition to the one required by nonemptiness. -/
theorem exponent_multiplicities_force_shared_seed_primes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ao : Odd (n.factorization 2)) (no3 : 3∉splitOddPrimes n) :
    let a := n.factorization 2
    let P := a.primeFactors.filter (fun l => l%6=5)
    let S := (splitOddPrimes n).filter (fun q => q%6=5 ∧ q∣2^a+1 ∧ ¬q∣a)
    P.Nonempty → 1 + (∑ l∈P, (a.factorization l-1)) ≤ S.card := by
  classical
  intro a P S nonempty
  let m := P.min' nonempty
  have mm : m∈P := P.min'_mem _
  let D := P.sigma fun l => Finset.range (a.factorization l)
  have az : a≠0 := ao.pos.ne'
  have witness (x : Σ _ : ℕ, ℕ) (xm : x∈D) :
      ∃ p∈P.erase m ∪ S, orderOf (-2 : ZMod p)=x.1^(x.2+1) := by
    obtain ⟨lm,jm⟩ := Finset.mem_sigma.mp xm
    obtain ⟨lf,lr⟩ := Finset.mem_filter.mp lm
    have lp := Nat.prime_of_mem_primeFactors lf
    have dv := (lp.pow_dvd_iff_le_factorization az).mpr (Finset.mem_range.mp jm)
    obtain ⟨p,pp,pr,up,pd,ord,alt⟩ := prime_power_split_or_dvd h ao no3 lp lr x.2 dv
    refine ⟨p,?_,ord⟩
    by_cases inside : p∣a
    · apply Finset.mem_union_left
      have small : m≤x.1 := P.min'_le _ lm
      have base : x.1≤x.1^(x.2+1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right lp.pos (show 1≤x.2+1 by omega)
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,inside,az⟩,pr⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨alt.resolve_left inside,pr,
        seed_dvd_of_odd_multiple ao dv pd,inside⟩)
  choose! f maps order using witness
  have inj : Set.InjOn f ↑D := by
    rintro ⟨l,i⟩ xi ⟨r,j⟩ yj eq
    have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp xi).1).1
    have rp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp yj).1).1
    have same : l^(i+1)=r^(j+1) := (order _ xi).symm.trans (eq ▸ order _ yj)
    have div : l∣r^(j+1) := same ▸ dvd_pow_self l (Nat.succ_ne_zero i)
    have base := (Nat.prime_dvd_prime_iff_eq lp rp).mp (lp.dvd_of_dvd_pow div)
    change l=r at base
    subst r
    have e := pow_right_injective₀ lp.pos lp.ne_one same
    obtain rfl : i=j := by omega
    rfl
  have size := (Finset.card_le_card_of_injOn f (fun x xm => maps x xm) inj).trans (Finset.card_union_le ..)
  change D.card≤(P.erase m).card+S.card at size
  simp only [D,Finset.card_sigma,Finset.card_range,Finset.card_erase_of_mem mm] at size
  have sum : (∑l∈P,a.factorization l)=(∑l∈P,(a.factorization l-1))+P.card := by
    rw [show P.card=∑ _l∈P,1 by simp,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l lm
    have lf := (Finset.mem_filter.mp lm).1
    have pos := (Nat.prime_of_mem_primeFactors lf).factorization_pos_of_dvd az (Nat.dvd_of_mem_primeFactors lf)
    omega
  have pos := Finset.card_pos.mpr nonempty
  omega

/-- In particular, a single prime power dividing the odd exponent forces at
least its exponent's worth of distinct shared primes of the binary shift. -/
theorem exponent_prime_power_forces_many_shared_seed_primes {n l k : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (ao : Odd (n.factorization 2))
    (no3 : 3∉splitOddPrimes n) (hl : l.Prime) (hr : l%6=5) (dv : l^k∣n.factorization 2) :
    k ≤ ((splitOddPrimes n).filter (fun q => q%6=5 ∧ q∣2^n.factorization 2+1 ∧ ¬q∣n.factorization 2)).card := by
  let a := n.factorization 2
  let P := a.primeFactors.filter (fun p => p%6=5)
  let S := (splitOddPrimes n).filter (fun p => p%6=5 ∧ p∣2^a+1 ∧ ¬p∣a)
  have bound : k≤a.factorization l := (hl.pow_dvd_iff_le_factorization ao.pos.ne').mp dv
  by_cases zero : k=0
  · simp [zero]
  have lm : l∈P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,
    (dvd_pow_self l zero).trans dv,ao.pos.ne'⟩,hr⟩
  have count : 1+(∑p∈P,(a.factorization p-1))≤S.card :=
    exponent_multiplicities_force_shared_seed_primes h ao no3 ⟨l,lm⟩
  have one := Finset.single_le_sum (f:=fun p => a.factorization p-1) (fun _ _ => Nat.zero_le _) lm
  change k≤S.card
  omega


/-- Bound the odd components with an additional factor of two in their shifts. -/
def H1 : Prop := ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ n.primeFactors.card → 4 ≤ n.factorization 2 →
  ((n.primeFactors.erase 2).filter (fun p => 4 ∣ p^n.factorization p+1)).card ≤ k

/-- Bound components having an odd half-shift that shares a prime with
the complementary factor of n. -/
def H2 : Prop := ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ n.primeFactors.card → 4 ≤ n.factorization 2 →
  ((n.primeFactors.erase 2).filter (fun p =>
    ¬ 4 ∣ p^n.factorization p+1 ∧
    ¬ ((p^n.factorization p+1)/2).Coprime (n/((p^n.factorization p+1)/2)))).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H2 := by
  rintro ⟨j,one⟩ ⟨k,two⟩
  obtain ⟨B,bound⟩ := (finite_of_shared_mixed_cover (j+k)).bddAbove
  refine ⟨max B 3,fun n h many => ?_⟩
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases high : 4 ≤ n.factorization 2
  · apply le_trans _ (le_max_left B 3)
    have size : n.factorization 2 ≤ n := (Nat.lt_two_pow_self (n:=n.factorization 2)).le.trans
      (Nat.le_of_dvd h.2 (Nat.ordProj_dvd n 2))
    apply size.trans
    let A := (oddBases n).filter (fun p => 4 ∣ comp n p+1)
    let C := (oddBases n).filter (fun p => ¬4 ∣ comp n p+1 ∧ ¬(halfRow n p).Coprime (n/halfRow n p))
    have sub : sharedRows n ⊆ A∪C := by
      intro p m
      obtain ⟨pm,shared⟩ := Finset.mem_filter.mp m
      by_cases four : 4 ∣ comp n p+1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,four⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,four,shared⟩)
    have uc := (Finset.card_union_le A C).trans (Nat.add_le_add (one n h many high) (two n h many high))
    exact bound ⟨h,(A∪C).image Nat.log2,Finset.card_image_le.trans uc,fun _ pm =>
      Or.inl (Finset.mem_image_of_mem _ (sub pm))⟩
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R3
